/*
 * tiny_gltf_v3.h - C-first glTF 2.0 loader and writer API (v3)
 *
 * The MIT License (MIT)
 * Copyright (c) 2026 - Present: Syoyo Fujita
 *
 * Permission is hereby granted, free of charge, to any person obtaining a copy
 * of this software and associated documentation files (the "Software"), to deal
 * in the Software without restriction, including without limitation the rights
 * to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
 * copies of the Software, and to permit persons to whom the Software is
 * furnished to do so, subject to the following conditions:
 *
 * The above copyright notice and this permission notice shall be included in
 * all copies or substantial portions of the Software.
 *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
 * AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
 * OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
 * THE SOFTWARE.
 */

/*
 * Version: v3.0.0-alpha
 *
 * Ground-up C-centric API rewrite of tinygltf.
 * The default runtime implementation lives in tiny_gltf_v3.c.
 *
 * Key differences from v2:
 *   - Pure C POD structs (no STL containers in public API)
 *   - Arena-based memory management (single tg3_model_free() frees all)
 *   - Filesystem and image decoding OFF by default (opt-in)
 *   - Structured error reporting via tg3_error_stack
 *   - Per-item parse callbacks and a chunked writer (the JSON document is
 *     still parsed into memory first: these are notifications, not a
 *     memory-bounded streaming parser)
 *   - No RTTI, no exceptions required
 *   - C++20 coroutine facade (optional)
 *
 * Security considerations (read before processing untrusted glTF):
 *
 *   1. External URI loading. When TINYGLTF3_ENABLE_FS is defined and no custom
 *      tg3_fs_callbacks are supplied, the parser opens external buffer/image
 *      URIs through the libc default fopen(). The parser rejects URIs that
 *      contain '..' segments, leading '/' or '\\', Windows drive prefixes
 *      (e.g. "C:"), or NUL bytes — but it does NOT chroot or canonicalize the
 *      result. Production callers SHOULD provide a tg3_fs_callbacks with a
 *      read_file callback that confines reads to a known directory (e.g. via
 *      openat(AT_FDCWD, path, O_NOFOLLOW) plus a realpath() prefix check) when
 *      the input glTF is attacker-controlled.
 *
 *   2. Index validation. Many glTF fields are integer indices into model
 *      arrays (accessor.bufferView, primitive.material, scene.nodes[], etc.).
 *      With opts.validate_indices = 1 (the default) the parser rejects every
 *      out-of-range index after the structural parse and returns
 *      TG3_ERR_INVALID_INDEX. Set opts.validate_indices = 0 only when you
 *      need to round-trip raw or extension data and have your own validator.
 *
 *   3. Image decoding. The parser does not decode image bytes by default.
 *      Set opts.images_as_is = 1 (already the safe default for untrusted
 *      input) to skip any decoder and store raw bytes only.
 *
 *   4. Memory budget. The arena is capped at TINYGLTF3_MAX_MEMORY_BYTES
 *      (1 GB by default; configurable per-parse via tg3_memory_config).
 *      The parser returns TG3_ERR_OUT_OF_MEMORY rather than overcommitting.
 *
 *   5. Error message lifetime. Error strings on tg3_error_stack are
 *      arena-allocated and remain valid until tg3_model_free() is called.
 *      Read or copy them BEFORE freeing the model.
 */

#ifndef TINY_GLTF_V3_H_
#define TINY_GLTF_V3_H_

/* ======================================================================
 * Section 2: Configuration Macros
 * ====================================================================== */

/* Legacy single-translation-unit build mode: define in ONE C or C++ file */
/* #define TINYGLTF3_IMPLEMENTATION */

/* Opt-in features (OFF by default) */
/* #define TINYGLTF3_ENABLE_FS */   /* stdio-backed tg3_parse_file / tg3_write_to_file */
/* Image decoding (stb_image) is NOT implemented in the v3 runtime: image
 * payloads are always returned as raw bytes (opts.images_as_is). */

/* C++20 coroutines (auto-detected, or force) */
/* #define TINYGLTF3_ENABLE_COROUTINES */

/* SIMD for JSON parsing (forwarded to tinygltf_json.h) */
/* #define TINYGLTF3_JSON_SIMD_SSE2 */
/* #define TINYGLTF3_JSON_SIMD_AVX2 */
/* #define TINYGLTF3_JSON_SIMD_NEON */

/* Memory limits */
#ifndef TINYGLTF3_MAX_MEMORY_BYTES
#define TINYGLTF3_MAX_MEMORY_BYTES (1ULL << 30) /* 1 GB */
#endif

#ifndef TINYGLTF3_MAX_NESTING_DEPTH
#define TINYGLTF3_MAX_NESTING_DEPTH 512
#endif

#ifndef TINYGLTF3_MAX_STRING_LENGTH
#define TINYGLTF3_MAX_STRING_LENGTH (64 * 1024 * 1024) /* 64 MB */
#endif

/* Linkage control */
#ifndef TINYGLTF3_API
#define TINYGLTF3_API
#endif

/* Assert override */
#ifndef TINYGLTF3_ASSERT
#ifndef TINYGLTF3_NO_STDLIB
#include <assert.h>
#define TINYGLTF3_ASSERT(x) assert(x)
#else
#define TINYGLTF3_ASSERT(x) ((void)(x))
#endif
#endif

/* ======================================================================
 * Section 3: C Includes
 * ====================================================================== */

#include <stddef.h>
#include <stdint.h>
#include <stdarg.h>
#ifndef TINYGLTF3_NO_STDLIB
#include <string.h>
#include <stdlib.h>
#endif

#ifndef TINYGLTF3_MALLOC
#ifndef TINYGLTF3_NO_STDLIB
#define TINYGLTF3_MALLOC(sz) malloc(sz)
#else
#define TINYGLTF3_MALLOC(sz) NULL
#endif
#endif

#ifndef TINYGLTF3_REALLOC
#ifndef TINYGLTF3_NO_STDLIB
#define TINYGLTF3_REALLOC(ptr, sz) realloc((ptr), (sz))
#else
#define TINYGLTF3_REALLOC(ptr, sz) NULL
#endif
#endif

#ifndef TINYGLTF3_FREE
#ifndef TINYGLTF3_NO_STDLIB
#define TINYGLTF3_FREE(ptr) free(ptr)
#else
#define TINYGLTF3_FREE(ptr) ((void)(ptr))
#endif
#endif

/* ======================================================================
 * Section 4: Constants and Enums
 * ====================================================================== */

#ifdef __cplusplus
extern "C" {
#endif

/* Primitive modes */
#define TG3_MODE_POINTS         0
#define TG3_MODE_LINE           1
#define TG3_MODE_LINE_LOOP      2
#define TG3_MODE_LINE_STRIP     3
#define TG3_MODE_TRIANGLES      4
#define TG3_MODE_TRIANGLE_STRIP 5
#define TG3_MODE_TRIANGLE_FAN   6

/* Component types */
#define TG3_COMPONENT_TYPE_BYTE           5120
#define TG3_COMPONENT_TYPE_UNSIGNED_BYTE  5121
#define TG3_COMPONENT_TYPE_SHORT          5122
#define TG3_COMPONENT_TYPE_UNSIGNED_SHORT 5123
#define TG3_COMPONENT_TYPE_INT            5124
#define TG3_COMPONENT_TYPE_UNSIGNED_INT   5125
#define TG3_COMPONENT_TYPE_FLOAT          5126
#define TG3_COMPONENT_TYPE_DOUBLE         5130

/* Accessor types */
#define TG3_TYPE_VEC2   2
#define TG3_TYPE_VEC3   3
#define TG3_TYPE_VEC4   4
#define TG3_TYPE_MAT2   (32 + 2)
#define TG3_TYPE_MAT3   (32 + 3)
#define TG3_TYPE_MAT4   (32 + 4)
#define TG3_TYPE_SCALAR (64 + 1)
#define TG3_TYPE_VECTOR (64 + 4)
#define TG3_TYPE_MATRIX (64 + 16)

/* Texture filter */
#define TG3_TEXTURE_FILTER_NEAREST                9728
#define TG3_TEXTURE_FILTER_LINEAR                 9729
#define TG3_TEXTURE_FILTER_NEAREST_MIPMAP_NEAREST 9984
#define TG3_TEXTURE_FILTER_LINEAR_MIPMAP_NEAREST  9985
#define TG3_TEXTURE_FILTER_NEAREST_MIPMAP_LINEAR  9986
#define TG3_TEXTURE_FILTER_LINEAR_MIPMAP_LINEAR   9987

/* Texture wrap */
#define TG3_TEXTURE_WRAP_REPEAT          10497
#define TG3_TEXTURE_WRAP_CLAMP_TO_EDGE   33071
#define TG3_TEXTURE_WRAP_MIRRORED_REPEAT 33648

/* Image format */
#define TG3_IMAGE_FORMAT_JPEG 0
#define TG3_IMAGE_FORMAT_PNG  1
#define TG3_IMAGE_FORMAT_BMP  2
#define TG3_IMAGE_FORMAT_GIF  3

/* Texture format */
#define TG3_TEXTURE_FORMAT_ALPHA           6406
#define TG3_TEXTURE_FORMAT_RGB             6407
#define TG3_TEXTURE_FORMAT_RGBA            6408
#define TG3_TEXTURE_FORMAT_LUMINANCE       6409
#define TG3_TEXTURE_FORMAT_LUMINANCE_ALPHA 6410

/* Texture target / type */
#define TG3_TEXTURE_TARGET_TEXTURE2D    3553
#define TG3_TEXTURE_TYPE_UNSIGNED_BYTE  5121

/* Buffer targets */
#define TG3_TARGET_ARRAY_BUFFER         34962
#define TG3_TARGET_ELEMENT_ARRAY_BUFFER 34963

/* Sentinel for absent index */
#define TG3_INDEX_NONE (-1)

/* ----------------------------------------------------------------------
 * glTF 2.1 support  [TG3_GLTF21_UNSTABLE]
 *
 * glTF 2.1 is NOT a ratified Khronos specification. Everything marked
 * TG3_GLTF21_UNSTABLE (GLB container version 3 with 64-bit lengths,
 * `id`, `files`, `thumbnails`, the promoted-extension names below,
 * write_glb_64bit) follows a draft and may change incompatibly in any
 * release without a version bump. Reading a GLB v3 container pushes a
 * TG3_SEVERITY_WARNING.
 * ---------------------------------------------------------------------- */
#define TG3_GLTF21_UNSTABLE 1

/* glTF 2.1 promoted extension names [TG3_GLTF21_UNSTABLE] */
#define TG3_EXT_TEXTURE_WEBP "EXT_texture_webp"
#define TG3_EXT_MATERIALS_EMISSIVE_STRENGTH "KHR_materials_emissive_strength"
#define TG3_EXT_MESH_QUANTIZATION "KHR_mesh_quantization"
#define TG3_EXT_NODE_VISIBILITY "KHR_node_visibility"

/* Section check flags */
#define TG3_NO_REQUIRE       0x00
#define TG3_REQUIRE_VERSION  0x01
#define TG3_REQUIRE_SCENE    0x02
#define TG3_REQUIRE_SCENES   0x04
#define TG3_REQUIRE_NODES    0x08
#define TG3_REQUIRE_ACCESSORS    0x10
#define TG3_REQUIRE_BUFFERS      0x20
#define TG3_REQUIRE_BUFFER_VIEWS 0x40
#define TG3_REQUIRE_ALL          0x7f

/* Parse strictness.
 *
 * Spec-conformance rules (enum values, value ranges, required non-empty
 * arrays, ...; see formal/GlTF/Validate.lean for the normative list) are
 * reported as TG3_SEVERITY_WARNING under TG3_PERMISSIVE (the default) and as
 * TG3_SEVERITY_ERROR (parse fails) under TG3_STRICT.
 *
 * Memory-safety rules (out-of-range indices and byte ranges, unknown
 * component types) are always errors, independent of strictness; they can
 * only be disabled through validate_indices / validate_ranges. */
typedef enum tg3_strictness {
    TG3_PERMISSIVE = 0,
    TG3_STRICT     = 1
} tg3_strictness;

/* ======================================================================
 * Section 5: Foundation Types
 * ====================================================================== */

typedef struct tg3_str {
    const char *data;
    uint32_t    len;
} tg3_str;

typedef struct tg3_span_i32 {
    const int32_t *data;
    uint32_t       count;
} tg3_span_i32;

typedef struct tg3_span_f64 {
    const double *data;
    uint32_t      count;
} tg3_span_f64;

typedef struct tg3_span_u8 {
    const uint8_t *data;
    uint64_t       count;
} tg3_span_u8;

typedef struct tg3_str_int_pair {
    tg3_str  key;
    int32_t  value;
} tg3_str_int_pair;

/* ======================================================================
 * Section 6: Allocator Interface
 * ====================================================================== */

typedef struct tg3_allocator {
    void *(*alloc)(size_t size, void *user_data);
    void *(*realloc)(void *ptr, size_t old_size, size_t new_size, void *user_data);
    void  (*free)(void *ptr, size_t size, void *user_data);
    void  *user_data;
} tg3_allocator;

/* ======================================================================
 * Section 7: Error Reporting
 * ====================================================================== */

typedef enum tg3_severity {
    TG3_SEVERITY_INFO    = 0,
    TG3_SEVERITY_WARNING = 1,
    TG3_SEVERITY_ERROR   = 2
} tg3_severity;

typedef enum tg3_error_code {
    TG3_OK = 0,

    /* I/O errors: 1-9 */
    TG3_ERR_FILE_NOT_FOUND     = 1,
    TG3_ERR_FILE_READ          = 2,
    TG3_ERR_FILE_WRITE         = 3,
    TG3_ERR_FILE_TOO_LARGE     = 4,

    /* JSON errors: 10-19 */
    TG3_ERR_JSON_PARSE         = 10,
    TG3_ERR_JSON_TYPE_MISMATCH = 11,
    TG3_ERR_JSON_MISSING_FIELD = 12,
    TG3_ERR_JSON_INVALID_VALUE = 13,

    /* GLB errors: 20-29 */
    TG3_ERR_GLB_INVALID_MAGIC  = 20,
    TG3_ERR_GLB_INVALID_VERSION = 21,
    TG3_ERR_GLB_INVALID_HEADER = 22,
    TG3_ERR_GLB_CHUNK_ERROR    = 23,
    TG3_ERR_GLB_SIZE_MISMATCH  = 24,

    /* Schema / validation errors: 30-49 */
    TG3_ERR_MISSING_REQUIRED   = 30,
    TG3_ERR_INVALID_INDEX      = 31,
    TG3_ERR_INVALID_TYPE       = 32,
    TG3_ERR_INVALID_VALUE      = 33,
    TG3_ERR_INVALID_ACCESSOR   = 34,
    TG3_ERR_INVALID_BUFFER     = 35,
    TG3_ERR_INVALID_BUFFER_VIEW = 36,
    TG3_ERR_INVALID_IMAGE      = 37,
    TG3_ERR_INVALID_MATERIAL   = 38,
    TG3_ERR_INVALID_MESH       = 39,
    TG3_ERR_INVALID_NODE       = 40,
    TG3_ERR_INVALID_ANIMATION  = 41,
    TG3_ERR_INVALID_SKIN       = 42,
    TG3_ERR_INVALID_CAMERA     = 43,
    TG3_ERR_INVALID_SCENE      = 44,
    TG3_ERR_BUFFER_SIZE_MISMATCH = 45,

    /* Resource errors: 50-59 */
    TG3_ERR_OUT_OF_MEMORY      = 50,
    TG3_ERR_DATA_URI_DECODE    = 51,
    TG3_ERR_BASE64_DECODE      = 52,
    TG3_ERR_EXTERNAL_RESOURCE  = 53,
    TG3_ERR_IMAGE_DECODE       = 54,

    /* Callback errors: 60-69 */
    TG3_ERR_CALLBACK_FAILED    = 60,
    TG3_ERR_FS_NOT_AVAILABLE   = 61,

    /* Streaming errors: 70-79 */
    TG3_ERR_STREAM_ABORTED     = 70,

    /* Writer errors: 80-89 */
    TG3_ERR_WRITE_FAILED       = 80,
    TG3_ERR_SERIALIZE_FAILED   = 81
} tg3_error_code;

typedef struct tg3_error_entry {
    tg3_severity   severity;
    tg3_error_code code;
    const char    *message;     /* Null-terminated; valid until tg3_error_stack_free() */
    const char    *json_path;   /* e.g. "/meshes/0/primitives/1" or NULL */
    int64_t        byte_offset; /* -1 if unknown */
} tg3_error_entry;

typedef struct tg3_error_stack {
    tg3_error_entry *entries;
    uint32_t         count;
    uint32_t         capacity;
    int32_t          has_error;   /* 1 if any entry with severity == ERROR */
    uint32_t         error_count; /* errors reported, including any that could not be stored */
    void            *owned_messages; /* internal: message blocks owned by this stack */
} tg3_error_stack;

/* Error stack query functions */
TINYGLTF3_API int32_t  tg3_errors_has_error(const tg3_error_stack *es);
TINYGLTF3_API uint32_t tg3_errors_count(const tg3_error_stack *es);
TINYGLTF3_API const tg3_error_entry *tg3_errors_get(const tg3_error_stack *es,
                                                     uint32_t index);

/* ======================================================================
 * Section 8: Generic Value Type (for extras/extensions)
 * ====================================================================== */

typedef enum tg3_value_type {
    TG3_VALUE_NULL   = 0,
    TG3_VALUE_BOOL   = 1,
    TG3_VALUE_INT    = 2,
    TG3_VALUE_REAL   = 3,
    TG3_VALUE_STRING = 4,
    TG3_VALUE_ARRAY  = 5,
    TG3_VALUE_BINARY = 6,
    TG3_VALUE_OBJECT = 7
} tg3_value_type;

typedef struct tg3_kv_pair tg3_kv_pair;

typedef struct tg3_value {
    tg3_value_type type;
    union {
        int32_t  bool_val;
        int64_t  int_val;
        double   real_val;
    };
    tg3_str                string_val;
    const struct tg3_value *array_data;
    uint32_t               array_count;
    const tg3_kv_pair      *object_data;
    uint32_t               object_count;
    tg3_span_u8            binary_val;
} tg3_value;

struct tg3_kv_pair {
    tg3_str   key;
    tg3_value value;
};

typedef struct tg3_extension {
    tg3_str   name;
    tg3_value value;
} tg3_extension;

typedef struct tg3_extras_ext {
    const tg3_value     *extras;           /* NULL if absent */
    const tg3_extension *extensions;       /* Array */
    uint32_t             extensions_count;
    tg3_str              extras_json;      /* Raw JSON if store_original_json */
    tg3_str              extensions_json;
    tg3_str              id;               /* glTF 2.1 unique id (optional) [TG3_GLTF21_UNSTABLE] */
} tg3_extras_ext;

/* ======================================================================
 * Section 9: Core POD Structs
 * ====================================================================== */

/* --- Asset --- */
typedef struct tg3_asset {
    tg3_str       version;    /* Required, e.g. "2.0" */
    tg3_str       generator;
    tg3_str       min_version;
    tg3_str       copyright;
    tg3_extras_ext ext;
} tg3_asset;

/* --- Buffer --- */
typedef struct tg3_buffer {
    tg3_str       name;
    uint64_t      byte_length;  /* Declared buffer.byteLength */
    tg3_span_u8   data;
    tg3_str       uri;
    tg3_extras_ext ext;
} tg3_buffer;

/* --- BufferView --- */
typedef struct tg3_buffer_view {
    tg3_str       name;
    int32_t       buffer;       /* Index, required */
    uint64_t      byte_offset;
    uint64_t      byte_length;  /* Required */
    uint32_t      byte_stride;  /* 0 = tightly packed */
    int32_t       target;       /* 0 = unspecified */
    int32_t       draco_decoded;
    tg3_extras_ext ext;
} tg3_buffer_view;

/* --- Accessor Sparse --- */
typedef struct tg3_accessor_sparse_indices {
    uint64_t  byte_offset;
    int32_t   buffer_view; /* Required */
    int32_t   component_type; /* Required */
    tg3_extras_ext ext;
} tg3_accessor_sparse_indices;

typedef struct tg3_accessor_sparse_values {
    int32_t   buffer_view; /* Required */
    uint64_t  byte_offset;
    tg3_extras_ext ext;
} tg3_accessor_sparse_values;

typedef struct tg3_accessor_sparse {
    int32_t  count;      /* Required if sparse */
    int32_t  is_sparse;  /* 0 or 1 */
    tg3_accessor_sparse_indices indices;
    tg3_accessor_sparse_values  values;
    tg3_extras_ext ext;
} tg3_accessor_sparse;

/* --- Accessor --- */
typedef struct tg3_accessor {
    tg3_str       name;
    int32_t       buffer_view;    /* -1 if absent */
    uint64_t      byte_offset;
    int32_t       normalized;     /* 0 or 1 */
    int32_t       component_type; /* Required */
    uint64_t      count;          /* Required */
    int32_t       type;           /* Required: TG3_TYPE_* */
    const double *min_values;
    uint32_t      min_values_count;
    const double *max_values;
    uint32_t      max_values_count;
    tg3_accessor_sparse sparse;
    tg3_extras_ext ext;
} tg3_accessor;

/* --- Image --- */
typedef struct tg3_image {
    tg3_str       name;
    int32_t       width;
    int32_t       height;
    int32_t       component;  /* Channels */
    int32_t       bits;       /* Bits per channel */
    int32_t       pixel_type; /* Component type */
    tg3_span_u8   image;      /* Decoded pixel data (or raw if as_is) */
    int32_t       buffer_view; /* -1 if absent */
    tg3_str       mime_type;
    tg3_str       uri;
    int32_t       as_is;
    tg3_extras_ext ext;
} tg3_image;

/* --- Sampler --- */
typedef struct tg3_sampler {
    tg3_str  name;
    int32_t  min_filter;  /* -1 = unspecified */
    int32_t  mag_filter;  /* -1 = unspecified */
    int32_t  wrap_s;      /* Default: TG3_TEXTURE_WRAP_REPEAT */
    int32_t  wrap_t;      /* Default: TG3_TEXTURE_WRAP_REPEAT */
    tg3_extras_ext ext;
} tg3_sampler;

/* --- Texture --- */
typedef struct tg3_texture {
    tg3_str  name;
    int32_t  sampler;  /* -1 if absent */
    int32_t  source;   /* -1 if absent */
    tg3_extras_ext ext;
} tg3_texture;

/* --- TextureInfo --- */
typedef struct tg3_texture_info {
    int32_t  index;     /* -1 if absent */
    int32_t  tex_coord; /* Default: 0 */
    tg3_extras_ext ext;
} tg3_texture_info;

/* --- NormalTextureInfo --- */
typedef struct tg3_normal_texture_info {
    int32_t  index;
    int32_t  tex_coord;
    double   scale;     /* Default: 1.0 */
    tg3_extras_ext ext;
} tg3_normal_texture_info;

/* --- OcclusionTextureInfo --- */
typedef struct tg3_occlusion_texture_info {
    int32_t  index;
    int32_t  tex_coord;
    double   strength;  /* Default: 1.0 */
    tg3_extras_ext ext;
} tg3_occlusion_texture_info;

/* --- PBR Metallic Roughness --- */
typedef struct tg3_pbr_metallic_roughness {
    double             base_color_factor[4]; /* Default: {1,1,1,1} */
    tg3_texture_info   base_color_texture;
    double             metallic_factor;      /* Default: 1.0 */
    double             roughness_factor;     /* Default: 1.0 */
    tg3_texture_info   metallic_roughness_texture;
    tg3_extras_ext     ext;
} tg3_pbr_metallic_roughness;

/* --- Material --- */
typedef struct tg3_material {
    tg3_str                     name;
    double                      emissive_factor[3]; /* Default: {0,0,0} */
    tg3_str                     alpha_mode;         /* "OPAQUE","MASK","BLEND" */
    double                      alpha_cutoff;       /* Default: 0.5 */
    int32_t                     double_sided;       /* 0 or 1 */
    const int32_t              *lods;
    uint32_t                    lods_count;
    tg3_pbr_metallic_roughness  pbr_metallic_roughness;
    tg3_normal_texture_info     normal_texture;
    tg3_occlusion_texture_info  occlusion_texture;
    tg3_texture_info            emissive_texture;
    tg3_extras_ext              ext;
} tg3_material;

/* --- Primitive --- */
typedef struct tg3_primitive {
    const tg3_str_int_pair *attributes;
    uint32_t                attributes_count;
    int32_t                 material;  /* -1 if absent */
    int32_t                 indices;   /* -1 if absent */
    int32_t                 mode;      /* -1 = default (TRIANGLES) */

    /* Morph targets: array of arrays of attribute pairs */
    const tg3_str_int_pair *const *targets;
    const uint32_t         *target_attribute_counts;
    uint32_t                targets_count;

    tg3_extras_ext ext;
} tg3_primitive;

/* --- Mesh --- */
typedef struct tg3_mesh {
    tg3_str              name;
    const tg3_primitive *primitives;
    uint32_t             primitives_count;
    const double        *weights;
    uint32_t             weights_count;
    tg3_extras_ext       ext;
} tg3_mesh;

/* --- Node --- */
typedef struct tg3_node {
    tg3_str       name;
    int32_t       camera;     /* -1 if absent */
    int32_t       skin;       /* -1 if absent */
    int32_t       mesh;       /* -1 if absent */
    int32_t       light;      /* -1 if absent (KHR_lights_punctual) */
    int32_t       emitter;    /* -1 if absent (KHR_audio) */

    const int32_t *lods;
    uint32_t       lods_count;
    const int32_t *children;
    uint32_t       children_count;

    double         rotation[4];     /* Default: {0,0,0,1} */
    double         scale[3];        /* Default: {1,1,1} */
    double         translation[3];  /* Default: {0,0,0} */
    double         matrix[16];      /* Identity if not set */
    int32_t        has_matrix;      /* 1 if matrix was specified */

    const double  *weights;
    uint32_t       weights_count;

    tg3_extras_ext ext;
} tg3_node;

/* --- Skin --- */
typedef struct tg3_skin {
    tg3_str        name;
    int32_t        inverse_bind_matrices; /* -1 if absent */
    int32_t        skeleton;              /* -1 if absent */
    const int32_t *joints;
    uint32_t       joints_count;
    tg3_extras_ext ext;
} tg3_skin;

/* --- Animation --- */
typedef struct tg3_animation_channel_target {
    int32_t  node;    /* -1 if absent */
    tg3_str  path;    /* "translation","rotation","scale","weights" */
    tg3_extras_ext ext;
} tg3_animation_channel_target;

typedef struct tg3_animation_channel {
    int32_t  sampler; /* Required */
    tg3_animation_channel_target target;
    tg3_extras_ext ext;
} tg3_animation_channel;

typedef struct tg3_animation_sampler {
    int32_t  input;          /* Required */
    int32_t  output;         /* Required */
    tg3_str  interpolation;  /* "LINEAR","STEP","CUBICSPLINE" */
    tg3_extras_ext ext;
} tg3_animation_sampler;

typedef struct tg3_animation {
    tg3_str                      name;
    const tg3_animation_channel *channels;
    uint32_t                     channels_count;
    const tg3_animation_sampler *samplers;
    uint32_t                     samplers_count;
    tg3_extras_ext               ext;
} tg3_animation;

/* --- Camera --- */
typedef struct tg3_perspective_camera {
    double aspect_ratio;
    double yfov;
    double zfar;  /* 0 = infinite */
    double znear;
    tg3_extras_ext ext;
} tg3_perspective_camera;

typedef struct tg3_orthographic_camera {
    double xmag;
    double ymag;
    double zfar;
    double znear;
    tg3_extras_ext ext;
} tg3_orthographic_camera;

typedef struct tg3_camera {
    tg3_str                  name;
    tg3_str                  type; /* "perspective" or "orthographic" */
    tg3_perspective_camera   perspective;
    tg3_orthographic_camera  orthographic;
    tg3_extras_ext           ext;
} tg3_camera;

/* --- Scene --- */
typedef struct tg3_scene {
    tg3_str        name;
    const int32_t *nodes;
    uint32_t       nodes_count;
    const int32_t *audio_emitters;
    uint32_t       audio_emitters_count;
    tg3_extras_ext ext;
} tg3_scene;

/* --- Light (KHR_lights_punctual) --- */
typedef struct tg3_spot_light {
    double inner_cone_angle; /* Default: 0 */
    double outer_cone_angle; /* Default: PI/4 */
    tg3_extras_ext ext;
} tg3_spot_light;

typedef struct tg3_light {
    tg3_str        name;
    double         color[3];    /* Default: {1,1,1} */
    double         intensity;   /* Default: 1.0 */
    tg3_str        type;        /* "directional","point","spot" */
    double         range;       /* Default: 0 (infinite) */
    tg3_spot_light spot;
    tg3_extras_ext ext;
} tg3_light;

/* --- File (glTF 2.1 unified file reference) [TG3_GLTF21_UNSTABLE] --- */
typedef struct tg3_file {
    tg3_str  uri;
    tg3_str  mime_type;
    tg3_extras_ext ext;
} tg3_file;

/* --- Audio (KHR_audio) --- */
typedef struct tg3_audio_source {
    tg3_str        name;
    tg3_str        uri;
    int32_t        buffer_view; /* -1 if absent */
    tg3_str        mime_type;
    tg3_extras_ext ext;
} tg3_audio_source;

typedef struct tg3_positional_emitter {
    double cone_inner_angle;   /* Default: 2*PI */
    double cone_outer_angle;   /* Default: 2*PI */
    double cone_outer_gain;    /* Default: 0 */
    double max_distance;       /* Default: 100 */
    double ref_distance;       /* Default: 1 */
    double rolloff_factor;     /* Default: 1 */
    tg3_extras_ext ext;
} tg3_positional_emitter;

typedef struct tg3_audio_emitter {
    tg3_str              name;
    double               gain;           /* Default: 1.0 */
    int32_t              loop;           /* Default: 0 */
    int32_t              playing;        /* Default: 0 */
    tg3_str              type;           /* "positional" or "global" */
    tg3_str              distance_model; /* "linear","inverse","exponential" */
    tg3_positional_emitter positional;
    int32_t              source;         /* -1 if absent */
    tg3_extras_ext       ext;
} tg3_audio_emitter;

/* ======================================================================
 * Section 10: Model Container
 * ====================================================================== */

/* Opaque arena type */
struct tg3_arena;

typedef struct tg3_model {
    struct tg3_arena *arena_;  /* Internal, all memory owned here */

    const tg3_accessor      *accessors;      uint32_t accessors_count;
    const tg3_animation     *animations;     uint32_t animations_count;
    const tg3_buffer        *buffers;        uint32_t buffers_count;
    const tg3_buffer_view   *buffer_views;   uint32_t buffer_views_count;
    const tg3_material      *materials;      uint32_t materials_count;
    const tg3_mesh          *meshes;         uint32_t meshes_count;
    const tg3_node          *nodes;          uint32_t nodes_count;
    const tg3_texture       *textures;       uint32_t textures_count;
    const tg3_image         *images;         uint32_t images_count;
    const tg3_skin          *skins;          uint32_t skins_count;
    const tg3_sampler       *samplers;       uint32_t samplers_count;
    const tg3_camera        *cameras;        uint32_t cameras_count;
    const tg3_scene         *scenes;         uint32_t scenes_count;
    const tg3_light         *lights;         uint32_t lights_count;
    const tg3_audio_emitter *audio_emitters; uint32_t audio_emitters_count;
    const tg3_audio_source  *audio_sources;  uint32_t audio_sources_count;
    const tg3_file          *files;          uint32_t files_count;

    /* glTF 2.1 thumbnails (image indices) [TG3_GLTF21_UNSTABLE] */
    const int32_t           *thumbnails;     uint32_t thumbnails_count;

    int32_t    default_scene;
    const tg3_str *extensions_used;      uint32_t extensions_used_count;
    const tg3_str *extensions_required;  uint32_t extensions_required_count;
    tg3_asset  asset;
    tg3_extras_ext ext;
} tg3_model;

/* ======================================================================
 * Section 11: Callback Typedefs
 * ====================================================================== */

/* --- Filesystem Callbacks ---
 *
 * What the parser promises, and what it expects from the callbacks:
 *
 * read_file(&data, &size, path, path_len, user_data)
 *   `path` holds path_len bytes followed by a NUL. Return nonzero on success
 *   with *data and *size set; the bytes must stay readable and unchanged until
 *   free_file, and must not overlap memory the parser uses. Return 0 on
 *   failure; *data and *size are then ignored. Success with data == NULL and
 *   size > 0 counts as a failure.
 * free_file(data, size, user_data)
 *   Called exactly once for every successful read_file with data != NULL, with
 *   the same data and size, last opened first. May be NULL: then nothing is
 *   released and the files stay the caller's business.
 *
 * The parser copies what it keeps; the model never points into a file.
 *
 * The path of an external buffer is the base directory, a separator if needed,
 * and the percent-decoded URI: "my%20file.bin" is the file "my file.bin". A '%'
 * without two hexadecimal digits after it stands for itself. The decoded name
 * is checked first: absolute paths, '..' segments and NUL bytes are rejected,
 * and so are paths of 4096 bytes or more. tg3_buffer.uri keeps the URI as it
 * is in the file. */

typedef int32_t (*tg3_file_exists_fn)(const char *path, uint32_t path_len,
                                      void *user_data);

typedef int32_t (*tg3_read_file_fn)(uint8_t **out_data, uint64_t *out_size,
                                    const char *path, uint32_t path_len,
                                    void *user_data);

typedef void (*tg3_free_file_fn)(uint8_t *data, uint64_t size,
                                  void *user_data);

typedef int32_t (*tg3_write_file_fn)(const char *path, uint32_t path_len,
                                     const uint8_t *data, uint64_t size,
                                     void *user_data);

typedef int32_t (*tg3_resolve_path_fn)(char *out_path, uint32_t out_cap,
                                       uint32_t *out_len,
                                       const char *path, uint32_t path_len,
                                       void *user_data);

typedef int32_t (*tg3_get_file_size_fn)(uint64_t *out_size,
                                        const char *path, uint32_t path_len,
                                        void *user_data);

typedef struct tg3_fs_callbacks {
    tg3_file_exists_fn   file_exists;
    tg3_read_file_fn     read_file;
    tg3_free_file_fn     free_file;
    tg3_write_file_fn    write_file;
    tg3_resolve_path_fn  resolve_path;
    tg3_get_file_size_fn get_file_size;
    void                *user_data;
} tg3_fs_callbacks;

/* --- Image Callbacks --- */

typedef struct tg3_image_request {
    const uint8_t *data;
    uint64_t       data_size;
    int32_t        image_index;
    int32_t        req_width;
    int32_t        req_height;
    const char    *mime_type;
} tg3_image_request;

typedef struct tg3_image_result {
    uint8_t  *pixels;     /* Caller must allocate */
    int32_t   width;
    int32_t   height;
    int32_t   component;
    int32_t   bits;
    int32_t   pixel_type;
} tg3_image_result;

typedef int32_t (*tg3_load_image_fn)(tg3_image_result *result,
                                     const tg3_image_request *request,
                                     void *user_data);

typedef void (*tg3_free_image_fn)(uint8_t *pixels, void *user_data);

typedef struct tg3_image_callbacks {
    tg3_load_image_fn  load_image;
    tg3_free_image_fn  free_image;
    void              *user_data;
} tg3_image_callbacks;

/* --- URI Callbacks ---
 * Reserved: neither the parser nor the writer calls these. The parser decodes
 * percent-encoded buffer URIs itself (see tg3_fs_callbacks above). */

typedef int32_t (*tg3_uri_encode_fn)(char *out, uint32_t out_cap,
                                     uint32_t *out_len,
                                     const char *uri, uint32_t uri_len,
                                     const char *obj_type,
                                     void *user_data);

typedef int32_t (*tg3_uri_decode_fn)(char *out, uint32_t out_cap,
                                     uint32_t *out_len,
                                     const char *uri, uint32_t uri_len,
                                     void *user_data);

typedef struct tg3_uri_callbacks {
    tg3_uri_encode_fn encode;
    tg3_uri_decode_fn decode;
    void             *user_data;
} tg3_uri_callbacks;

/* --- Per-item parse callbacks ---
 * Fired for each object once its array has been parsed; returning
 * TG3_STREAM_ABORT makes the parse fail with TG3_ERR_STREAM_ABORTED.
 * The element is readable during the call and must not be changed; the model
 * is not finished or validated yet, so indices may still be out of range. */

typedef enum tg3_stream_action {
    TG3_STREAM_CONTINUE = 0,
    TG3_STREAM_ABORT    = 1,
    TG3_STREAM_SKIP     = 2
} tg3_stream_action;

typedef tg3_stream_action (*tg3_on_asset_fn)(const tg3_asset *a, void *ud);
typedef tg3_stream_action (*tg3_on_buffer_fn)(const tg3_buffer *b, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_buffer_view_fn)(const tg3_buffer_view *bv, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_accessor_fn)(const tg3_accessor *a, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_mesh_fn)(const tg3_mesh *m, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_node_fn)(const tg3_node *n, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_material_fn)(const tg3_material *m, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_texture_fn)(const tg3_texture *t, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_image_fn)(const tg3_image *img, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_sampler_fn)(const tg3_sampler *s, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_animation_fn)(const tg3_animation *a, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_skin_fn)(const tg3_skin *s, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_camera_fn)(const tg3_camera *c, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_scene_fn)(const tg3_scene *s, int32_t idx, void *ud);
typedef tg3_stream_action (*tg3_on_light_fn)(const tg3_light *l, int32_t idx, void *ud);

typedef struct tg3_stream_callbacks {
    tg3_on_asset_fn       on_asset;
    tg3_on_buffer_fn      on_buffer;
    tg3_on_buffer_view_fn on_buffer_view;
    tg3_on_accessor_fn    on_accessor;
    tg3_on_mesh_fn        on_mesh;
    tg3_on_node_fn        on_node;
    tg3_on_material_fn    on_material;
    tg3_on_texture_fn     on_texture;
    tg3_on_image_fn       on_image;
    tg3_on_sampler_fn     on_sampler;
    tg3_on_animation_fn   on_animation;
    tg3_on_skin_fn        on_skin;
    tg3_on_camera_fn      on_camera;
    tg3_on_scene_fn       on_scene;
    tg3_on_light_fn       on_light;
    void                 *user_data;
} tg3_stream_callbacks;

/* --- Progress Callback --- */

typedef struct tg3_progress_info {
    uint64_t    bytes_processed;
    uint64_t    bytes_total;
    uint32_t    elements_parsed;
    const char *current_section; /* e.g. "meshes", "nodes" */
} tg3_progress_info;

typedef int32_t (*tg3_progress_fn)(const tg3_progress_info *info,
                                    void *user_data);

/* --- Write Chunk Callback (for streaming writer) --- */

typedef int32_t (*tg3_write_chunk_fn)(const uint8_t *data, uint64_t size,
                                      void *user_data);

/* ======================================================================
 * Section 12: Options Structs
 * ====================================================================== */

typedef struct tg3_memory_config {
    uint64_t       memory_budget;     /* 0 = use TINYGLTF3_MAX_MEMORY_BYTES */
    uint64_t       max_single_alloc;  /* 0 = no limit */
    uint32_t       arena_block_size;  /* 0 = default (256KB) */
    tg3_allocator  allocator;         /* All zero = use malloc/free */
} tg3_memory_config;

typedef struct tg3_parse_options {
    uint32_t             required_sections; /* TG3_REQUIRE_* flags */
    tg3_strictness       strictness;
    tg3_memory_config    memory;

    tg3_fs_callbacks     fs;
    tg3_uri_callbacks    uri;
    tg3_image_callbacks  image;
    tg3_stream_callbacks *stream;  /* NULL = no streaming */
    tg3_progress_fn      progress;
    void                *progress_user_data;

    int32_t  images_as_is;              /* 1 = don't decode images */
    int32_t  preserve_image_channels;   /* 1 = keep original channels */
    int32_t  store_original_json;       /* 1 = store raw JSON strings */
    int32_t  skip_extras_values;        /* 1 = skip materializing extras and
                                        *     unknown extension value trees */
    int32_t  borrow_input_buffers;      /* 1 = GLB BIN buffer spans may point
                                        *     into caller-owned input data.
                                        *     Ignored by tg3_parse_file, which
                                        *     frees its input. */
    int32_t  parse_float32;            /* 1 = parse JSON floats as float32 for speed
                                        *     (breaks strict double-precision conformance
                                        *      but sufficient for glTF data which is
                                        *      typically single-precision anyway) */
    int32_t  validate_indices;          /* 1 = reject out-of-range index fields
                                        *     after parse so naive consumers cannot
                                        *     dereference attacker-controlled indices.
                                        *     Default: 1. Set to 0 to skip (raw mode). */
    int32_t  validate_ranges;           /* 1 = reject out-of-range byte ranges
                                         *     (buffer/bufferView/accessor/sparse)
                                         *     and invalid component types.
                                         *     Default: 1. Set to 0 only when the
                                         *     caller performs its own checks. */
    uint64_t max_external_file_size;    /* 0 = no limit */
} tg3_parse_options;

typedef struct tg3_write_options {
    int32_t          pretty_print;     /* 1 = indented JSON */
    int32_t          write_binary;     /* 1 = GLB format */
    int32_t          write_glb_64bit;  /* 1 = emit GLB container v3 with 64-bit
                                        *     lengths (glTF 2.1) [TG3_GLTF21_UNSTABLE] */
    int32_t          embed_images;     /* 1 = embed as data URIs */
    int32_t          embed_buffers;    /* 1 = embed as data URIs */
    int32_t          serialize_defaults; /* 1 = write default values */
    tg3_fs_callbacks fs;
    tg3_uri_callbacks uri;
    tg3_memory_config memory;
} tg3_write_options;

/* ======================================================================
 * Section 13: Parser API
 * ====================================================================== */

/* Parse JSON glTF from memory */
TINYGLTF3_API tg3_error_code tg3_parse(
    tg3_model *model, tg3_error_stack *errors,
    const uint8_t *json_data, uint64_t json_size,
    const char *base_dir, uint32_t base_dir_len,
    const tg3_parse_options *options);

/* Parse GLB from memory */
TINYGLTF3_API tg3_error_code tg3_parse_glb(
    tg3_model *model, tg3_error_stack *errors,
    const uint8_t *glb_data, uint64_t glb_size,
    const char *base_dir, uint32_t base_dir_len,
    const tg3_parse_options *options);

/* Auto-detect format (JSON or GLB) and parse */
TINYGLTF3_API tg3_error_code tg3_parse_auto(
    tg3_model *model, tg3_error_stack *errors,
    const uint8_t *data, uint64_t size,
    const char *base_dir, uint32_t base_dir_len,
    const tg3_parse_options *options);

/* Parse from file (requires fs callbacks or TINYGLTF3_ENABLE_FS).
 * filename must be NUL-terminated at filename[filename_len]. External buffers
 * are looked up in the directory of the file. */
TINYGLTF3_API tg3_error_code tg3_parse_file(
    tg3_model *model, tg3_error_stack *errors,
    const char *filename, uint32_t filename_len,
    const tg3_parse_options *options);

/* Free model and all arena memory */
TINYGLTF3_API void tg3_model_free(tg3_model *model);

/* Initialize options to defaults */
TINYGLTF3_API void tg3_parse_options_init(tg3_parse_options *options);
TINYGLTF3_API void tg3_write_options_init(tg3_write_options *options);

/* Initialize error stack */
TINYGLTF3_API void tg3_error_stack_init(tg3_error_stack *es);
TINYGLTF3_API void tg3_error_stack_free(tg3_error_stack *es);

/* ======================================================================
 * Section 14: Writer API
 * ====================================================================== */

/* Write model to memory buffer */
TINYGLTF3_API tg3_error_code tg3_write_to_memory(
    const tg3_model *model, tg3_error_stack *errors,
    uint8_t **out_data, uint64_t *out_size,
    const tg3_write_options *options);

/* Write model to file */
TINYGLTF3_API tg3_error_code tg3_write_to_file(
    const tg3_model *model, tg3_error_stack *errors,
    const char *filename, uint32_t filename_len,
    const tg3_write_options *options);

/* Free memory from tg3_write_to_memory */
TINYGLTF3_API void tg3_write_free(uint8_t *data, const tg3_write_options *options);

/* --- Streaming Writer --- */

typedef struct tg3_writer tg3_writer;

TINYGLTF3_API tg3_writer *tg3_writer_create(
    tg3_write_chunk_fn chunk_fn, void *user_data,
    const tg3_write_options *options);

TINYGLTF3_API tg3_error_code tg3_writer_begin(tg3_writer *w, const tg3_asset *asset);
TINYGLTF3_API tg3_error_code tg3_writer_add_buffer(tg3_writer *w, const tg3_buffer *buf);
TINYGLTF3_API tg3_error_code tg3_writer_add_buffer_view(tg3_writer *w, const tg3_buffer_view *bv);
TINYGLTF3_API tg3_error_code tg3_writer_add_accessor(tg3_writer *w, const tg3_accessor *acc);
TINYGLTF3_API tg3_error_code tg3_writer_add_mesh(tg3_writer *w, const tg3_mesh *mesh);
TINYGLTF3_API tg3_error_code tg3_writer_add_node(tg3_writer *w, const tg3_node *node);
TINYGLTF3_API tg3_error_code tg3_writer_add_material(tg3_writer *w, const tg3_material *mat);
TINYGLTF3_API tg3_error_code tg3_writer_add_texture(tg3_writer *w, const tg3_texture *tex);
TINYGLTF3_API tg3_error_code tg3_writer_add_image(tg3_writer *w, const tg3_image *img);
TINYGLTF3_API tg3_error_code tg3_writer_add_sampler(tg3_writer *w, const tg3_sampler *samp);
TINYGLTF3_API tg3_error_code tg3_writer_add_animation(tg3_writer *w, const tg3_animation *anim);
TINYGLTF3_API tg3_error_code tg3_writer_add_skin(tg3_writer *w, const tg3_skin *skin);
TINYGLTF3_API tg3_error_code tg3_writer_add_camera(tg3_writer *w, const tg3_camera *cam);
TINYGLTF3_API tg3_error_code tg3_writer_add_scene(tg3_writer *w, const tg3_scene *scene);
TINYGLTF3_API tg3_error_code tg3_writer_add_light(tg3_writer *w, const tg3_light *light);
TINYGLTF3_API tg3_error_code tg3_writer_end(tg3_writer *w);
TINYGLTF3_API void           tg3_writer_destroy(tg3_writer *w);

/* ======================================================================
 * Section 15: Utility Functions
 * ====================================================================== */

/* Get component size in bytes */
TINYGLTF3_API int32_t tg3_component_size(int32_t component_type);

/* Get number of components for a type */
TINYGLTF3_API int32_t tg3_num_components(int32_t type);

/* Compute byte stride for an accessor */
TINYGLTF3_API int32_t tg3_accessor_byte_stride(const tg3_accessor *accessor,
                                                const tg3_buffer_view *buffer_view);

/* Check if a string is a data URI */
TINYGLTF3_API int32_t tg3_is_data_uri(const char *uri, uint32_t len);

/* Validate an already-parsed (or hand-built) model.
 * Runs the same checks as tg3_parse: memory-safety rules (indices, byte
 * ranges, component types) are always errors; spec-conformance rules are
 * warnings under TG3_PERMISSIVE and errors under TG3_STRICT.
 * Diagnostics are appended to `errors` (may be NULL). Returns TG3_OK when
 * no error-severity diagnostic was produced, otherwise the code of the first
 * failing rule class (TG3_ERR_INVALID_INDEX, TG3_ERR_INVALID_ACCESSOR,
 * TG3_ERR_INVALID_VALUE). Messages are stored in the model's arena, so the
 * error stack must not outlive the model when model->arena_ is non-NULL. */
TINYGLTF3_API tg3_error_code tg3_validate(const tg3_model *model,
                                          tg3_strictness strictness,
                                          tg3_error_stack *errors);

/* Check if a glTF version string is supported ("2.0" .. "2.9") */
TINYGLTF3_API int32_t tg3_gltf_version_supported(const char *version, uint32_t len);

/* tg3_str helpers */
TINYGLTF3_API int32_t tg3_str_equals(tg3_str a, tg3_str b);
TINYGLTF3_API int32_t tg3_str_equals_cstr(tg3_str a, const char *b);

#ifdef __cplusplus
} /* extern "C" */
#endif

/* ======================================================================
 * Section 16: C++ Convenience Wrappers
 * ====================================================================== */

#ifdef __cplusplus
namespace tinygltf3 {

/* RAII model wrapper */
class Model {
public:
    Model() { memset(&m_, 0, sizeof(m_)); m_.default_scene = -1; }
    ~Model() { tg3_model_free(&m_); }

    Model(const Model &) = delete;
    Model &operator=(const Model &) = delete;
    Model(Model &&o) noexcept : m_(o.m_) { memset(&o.m_, 0, sizeof(o.m_)); }
    Model &operator=(Model &&o) noexcept {
        if (this != &o) { tg3_model_free(&m_); m_ = o.m_; memset(&o.m_, 0, sizeof(o.m_)); }
        return *this;
    }

    tg3_model       *get()       { return &m_; }
    const tg3_model *get() const { return &m_; }
    tg3_model       *operator->()       { return &m_; }
    const tg3_model *operator->() const { return &m_; }

private:
    tg3_model m_;
};

/* RAII error stack wrapper */
class ErrorStack {
public:
    ErrorStack()  { tg3_error_stack_init(&es_); }
    ~ErrorStack() { tg3_error_stack_free(&es_); }

    ErrorStack(const ErrorStack &) = delete;
    ErrorStack &operator=(const ErrorStack &) = delete;

    tg3_error_stack       *get()       { return &es_; }
    const tg3_error_stack *get() const { return &es_; }

    bool has_error() const { return tg3_errors_has_error(&es_) != 0; }
    uint32_t count() const { return tg3_errors_count(&es_); }
    const tg3_error_entry *entry(uint32_t i) const { return tg3_errors_get(&es_, i); }

private:
    tg3_error_stack es_;
};

/* Parse helpers returning error code */
inline tg3_error_code parse_file(Model &model, ErrorStack &errors,
                                  const char *filename,
                                  const tg3_parse_options *options = nullptr) {
    tg3_parse_options opts;
    if (!options) { tg3_parse_options_init(&opts); options = &opts; }
    return tg3_parse_file(model.get(), errors.get(), filename,
                          filename ? (uint32_t)strlen(filename) : 0, options);
}

inline tg3_error_code parse(Model &model, ErrorStack &errors,
                             const uint8_t *data, uint64_t size,
                             const char *base_dir = "",
                             const tg3_parse_options *options = nullptr) {
    tg3_parse_options opts;
    if (!options) { tg3_parse_options_init(&opts); options = &opts; }
    return tg3_parse_auto(model.get(), errors.get(), data, size,
                          base_dir, base_dir ? (uint32_t)strlen(base_dir) : 0,
                          options);
}

} /* namespace tinygltf3 */
#endif /* __cplusplus */

/* ======================================================================
 * Section 17: C++20 Coroutine Facade
 * ====================================================================== */

#ifdef __cplusplus
#if defined(TINYGLTF3_ENABLE_COROUTINES) || \
    (defined(__cpp_impl_coroutine) && __cpp_impl_coroutine >= 201902L && \
     defined(__cpp_lib_coroutine) && __cpp_lib_coroutine >= 201902L)

#include <coroutine>

namespace tinygltf3 {

struct ParsedElement {
    enum Kind {
        Asset, Buffer, BufferView, Accessor, Mesh, Node, Material,
        Texture, Image, Sampler, Animation, Skin, Camera, Scene,
        Light, Done, Error
    };

    Kind    kind;
    int32_t index;

    union {
        const tg3_asset      *asset;
        const tg3_buffer     *buffer;
        const tg3_buffer_view *buffer_view;
        const tg3_accessor   *accessor;
        const tg3_mesh       *mesh;
        const tg3_node       *node;
        const tg3_material   *material;
        const tg3_texture    *texture;
        const tg3_image      *image;
        const tg3_sampler    *sampler;
        const tg3_animation  *animation;
        const tg3_skin       *skin;
        const tg3_camera     *camera;
        const tg3_scene      *scene;
        const tg3_light      *light;
        const void           *ptr;
    };

    tg3_error_code error_code;
};

class ParseGenerator {
public:
    struct promise_type {
        ParsedElement current_;
        std::suspend_always initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }
        ParseGenerator get_return_object() {
            return ParseGenerator(
                std::coroutine_handle<promise_type>::from_promise(*this));
        }
        std::suspend_always yield_value(ParsedElement elem) noexcept {
            current_ = elem;
            return {};
        }
        void return_void() {}
        void unhandled_exception() {}
    };

    ParseGenerator() : handle_(nullptr) {}
    explicit ParseGenerator(std::coroutine_handle<promise_type> h) : handle_(h) {}
    ~ParseGenerator() { if (handle_) handle_.destroy(); }

    ParseGenerator(const ParseGenerator &) = delete;
    ParseGenerator &operator=(const ParseGenerator &) = delete;
    ParseGenerator(ParseGenerator &&o) noexcept : handle_(o.handle_) { o.handle_ = nullptr; }
    ParseGenerator &operator=(ParseGenerator &&o) noexcept {
        if (this != &o) { if (handle_) handle_.destroy(); handle_ = o.handle_; o.handle_ = nullptr; }
        return *this;
    }

    bool next() {
        if (!handle_ || handle_.done()) return false;
        handle_.resume();
        return !handle_.done();
    }

    const ParsedElement &current() const { return handle_.promise().current_; }
    bool done() const { return !handle_ || handle_.done(); }

private:
    std::coroutine_handle<promise_type> handle_;
};

/* Coroutine parse front end: parses the input, then yields one element per
 * model object (asset first, then each array in glTF order, then Done).  A
 * parse failure yields a single Error element carrying the error code.  `model`
 * and `errors` must outlive the generator; keep `data` alive while iterating
 * when opts.borrow_input_buffers is set. */
inline ParseGenerator tg3_parse_coro(
    const uint8_t *data, uint64_t size,
    const char *base_dir, uint32_t base_dir_len,
    tg3_model *model, tg3_error_stack *errors,
    const tg3_parse_options *options) {
    ParsedElement elem{};
    tg3_error_code err;
    int32_t i;

    err = tg3_parse_auto(model, errors, data, size, base_dir, base_dir_len, options);
    elem.error_code = err;
    if (err != TG3_OK) {
        elem.kind = ParsedElement::Error;
        elem.index = -1;
        elem.ptr = nullptr;
        co_yield elem;
        co_return;
    }

    elem.kind = ParsedElement::Asset;
    elem.index = 0;
    elem.asset = &model->asset;
    co_yield elem;

#define TG3__CORO_YIELD_ALL(kind_name, member, array, count_field)            \
    for (i = 0; i < (int32_t)model->count_field; ++i) {                       \
        elem.kind = ParsedElement::kind_name;                                 \
        elem.index = i;                                                       \
        elem.member = &model->array[i];                                       \
        co_yield elem;                                                        \
    }
    TG3__CORO_YIELD_ALL(Buffer, buffer, buffers, buffers_count)
    TG3__CORO_YIELD_ALL(BufferView, buffer_view, buffer_views, buffer_views_count)
    TG3__CORO_YIELD_ALL(Accessor, accessor, accessors, accessors_count)
    TG3__CORO_YIELD_ALL(Mesh, mesh, meshes, meshes_count)
    TG3__CORO_YIELD_ALL(Node, node, nodes, nodes_count)
    TG3__CORO_YIELD_ALL(Material, material, materials, materials_count)
    TG3__CORO_YIELD_ALL(Texture, texture, textures, textures_count)
    TG3__CORO_YIELD_ALL(Image, image, images, images_count)
    TG3__CORO_YIELD_ALL(Sampler, sampler, samplers, samplers_count)
    TG3__CORO_YIELD_ALL(Animation, animation, animations, animations_count)
    TG3__CORO_YIELD_ALL(Skin, skin, skins, skins_count)
    TG3__CORO_YIELD_ALL(Camera, camera, cameras, cameras_count)
    TG3__CORO_YIELD_ALL(Scene, scene, scenes, scenes_count)
    TG3__CORO_YIELD_ALL(Light, light, lights, lights_count)
#undef TG3__CORO_YIELD_ALL

    elem.kind = ParsedElement::Done;
    elem.index = -1;
    elem.ptr = nullptr;
    co_yield elem;
}

} /* namespace tinygltf3 */

#endif /* coroutines */
#endif /* __cplusplus */

/* ======================================================================
 * Section 18: Implementation
 * ====================================================================== */

#ifdef TINYGLTF3_IMPLEMENTATION
#define TINYGLTF3_SOURCE_INCLUDED_FROM_HEADER 1
#include "tiny_gltf_v3.c"
#undef TINYGLTF3_SOURCE_INCLUDED_FROM_HEADER

/* Legacy header-only C++ implementation (superseded by tiny_gltf_v3.c,
 * which this header includes above) was removed. */
#endif /* TINYGLTF3_IMPLEMENTATION */

#endif /* TINY_GLTF_V3_H_ */
