#ifndef TINYGLTF3_SOURCE_INCLUDED_FROM_HEADER
#include "tiny_gltf_v3.h"
#endif
#ifdef TINYGLTF3_NO_STDLIB
#ifndef TINYGLTF_JSON_NO_STDLIB
#define TINYGLTF_JSON_NO_STDLIB
#endif
#endif
#ifndef TINYGLTF_JSON_MALLOC
#define TINYGLTF_JSON_MALLOC(sz) TINYGLTF3_MALLOC(sz)
#endif
#ifndef TINYGLTF_JSON_REALLOC
#define TINYGLTF_JSON_REALLOC(ptr, sz) TINYGLTF3_REALLOC((ptr), (sz))
#endif
#ifndef TINYGLTF_JSON_FREE
#define TINYGLTF_JSON_FREE(ptr) TINYGLTF3_FREE(ptr)
#endif
#define TINYGLTF_JSON_C_IMPLEMENTATION
#include "tinygltf_json_c.h"

#include <inttypes.h>
#ifndef TINYGLTF3_NO_STDLIB
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#endif

static void *tg3__memcpy(void *dst, const void *src, size_t size) {
#ifndef TINYGLTF3_NO_STDLIB
    return memcpy(dst, src, size);
#else
    unsigned char *d = (unsigned char *)dst;
    const unsigned char *s = (const unsigned char *)src;
    while (size--) *d++ = *s++;
    return dst;
#endif
}

static void *tg3__memset(void *dst, int value, size_t size) {
#ifndef TINYGLTF3_NO_STDLIB
    return memset(dst, value, size);
#else
    unsigned char *d = (unsigned char *)dst;
    while (size--) *d++ = (unsigned char)value;
    return dst;
#endif
}

static int tg3__memcmp(const void *a, const void *b, size_t size) {
#ifndef TINYGLTF3_NO_STDLIB
    return memcmp(a, b, size);
#else
    const unsigned char *pa = (const unsigned char *)a;
    const unsigned char *pb = (const unsigned char *)b;
    while (size--) {
        if (*pa != *pb) return (int)*pa - (int)*pb;
        ++pa;
        ++pb;
    }
    return 0;
#endif
}

static size_t tg3__strlen(const char *s) {
#ifndef TINYGLTF3_NO_STDLIB
    return strlen(s);
#else
    const char *p = s;
    while (*p) ++p;
    return (size_t)(p - s);
#endif
}

static int tg3__isfinite(double v) {
    return (tg3json__double_bits(v) & 0x7ff0000000000000ULL) != 0x7ff0000000000000ULL;
}

/* Let the compiler check format strings against their arguments. */
#if defined(__MINGW32__)
#define TG3__PRINTF_FORMAT(fmt_index, first_arg) __attribute__((format(gnu_printf, fmt_index, first_arg)))
#elif defined(__GNUC__) || defined(__clang__)
#define TG3__PRINTF_FORMAT(fmt_index, first_arg) __attribute__((format(printf, fmt_index, first_arg)))
#else
#define TG3__PRINTF_FORMAT(fmt_index, first_arg)
#endif

/* Internal diagnostic formats only. Return the number of bytes stored,
 * excluding the terminator. Stop reading arguments once the buffer fills. */
static int tg3__format_error(char *buf, size_t size, const char *fmt, va_list ap) {
    size_t n = 0;
    if (!size) return 0;
    while (*fmt && n < size - 1u) {
        char digits[32];
        const char *text = digits;
        size_t limit = size - 1u - n;
        if (*fmt != '%') {
            buf[n++] = *fmt++;
            continue;
        }
        ++fmt;
        if (*fmt == '%') {
            buf[n++] = *fmt++;
            continue;
        }
        if (*fmt == 'd') {
            tg3json__itoa(va_arg(ap, int), digits);
        } else if (*fmt == 'u') {
            tg3json__utoa(va_arg(ap, unsigned int), digits);
        } else if (fmt[0] == 'l' && fmt[1] == 'l' && fmt[2] == 'u') {
            tg3json__utoa(va_arg(ap, unsigned long long), digits);
            fmt += 2;
        } else if (*fmt == 's' || (fmt[0] == '.' && fmt[1] == '*' && fmt[2] == 's')) {
            if (*fmt == '.') {
                int precision = va_arg(ap, int);
                if (precision >= 0 && (size_t)precision < limit) limit = (size_t)precision;
                fmt += 2;
            }
            text = va_arg(ap, const char *);
            if (!text) text = "(null)";
        } else {
            /* An unknown conversion has no safe argument type to consume. */
            break;
        }
        ++fmt;
        while (limit && *text) {
            buf[n++] = *text++;
            --limit;
        }
    }
    buf[n] = '\0';
    return (int)n;
}

#ifndef TINYGLTF3_MEMCPY
#define TINYGLTF3_MEMCPY(dst, src, size) tg3__memcpy((dst), (src), (size))
#endif
#ifndef TINYGLTF3_MEMSET
#define TINYGLTF3_MEMSET(dst, value, size) tg3__memset((dst), (value), (size))
#endif
#ifndef TINYGLTF3_MEMCMP
#define TINYGLTF3_MEMCMP(a, b, size) tg3__memcmp((a), (b), (size))
#endif
#ifndef TINYGLTF3_STRLEN
#define TINYGLTF3_STRLEN(s) tg3__strlen((s))
#endif

#define TG3__ARENA_DEFAULT_BLOCK_SIZE (256u * 1024u)
#define TG3__ARENA_ALIGNMENT 8u

typedef struct tg3__arena_block {
    struct tg3__arena_block *next;
    uint8_t *base;
    size_t used;
    size_t capacity;
} tg3__arena_block;

typedef struct tg3_arena tg3_arena;

struct tg3_arena {
    tg3__arena_block *head;
    tg3__arena_block *current;
    size_t total_allocated;
    size_t memory_budget;
    size_t max_single_alloc;
    size_t block_size;
    tg3_allocator alloc;
};

/* Size of the longest path passed to fs.read_file for an external buffer,
 * including the terminating NUL. */
#define TG3__PATH_CAP 4096u

typedef struct tg3__parse_ctx {
    tg3_arena *arena;
    tg3_error_stack *errors;
    tg3_parse_options opts;
    const char *base_dir;
    uint32_t base_dir_len;
    const uint8_t *bin_data;
    uint64_t bin_size;
    int32_t is_binary;
    /* Set once an error is raised while building the model. Kept here, not read
     * back from `errors`, so the result is the same without an error stack. */
    int32_t has_error;
    /* Set once a string or array of the model could not be allocated: the parse
     * then returns TG3_ERR_OUT_OF_MEMORY instead of an incomplete model. */
    int32_t out_of_memory;
    /* Out-parameter of tg3__decode_data_uri while a buffer is parsed. */
    size_t decoded_len;
    /* Out-parameters of fs.read_file, and the path it is given, while the file
     * of a buffer is loaded. */
    uint8_t *file_data;
    uint64_t file_size;
    char path[TG3__PATH_CAP];
} tg3__parse_ctx;

struct tg3_writer {
    tg3_write_chunk_fn chunk_fn;
    void *user_data;
    tg3_write_options options;
    tg3json_value root;
    int begun;
};

static void *tg3__default_alloc(size_t size, void *ud) {
    (void)size;
    (void)ud;
    return TINYGLTF3_MALLOC(size);
}

static void *tg3__default_realloc(void *ptr, size_t old_size, size_t new_size, void *ud) {
    (void)ptr;
    (void)old_size;
    (void)new_size;
    (void)ud;
    return TINYGLTF3_REALLOC(ptr, new_size);
}

static void tg3__default_free(void *ptr, size_t size, void *ud) {
    (void)size;
    (void)ud;
    TINYGLTF3_FREE(ptr);
}

/* Field initialisation of a freshly allocated arena (verified core: the
 * allocator callbacks are set by tg3__arena_create). */
static void tg3__arena_init(tg3_arena *arena, uint64_t memory_budget,
                            uint64_t max_single_alloc, uint32_t block_size) {
    arena->head = NULL;
    arena->current = NULL;
    arena->total_allocated = 0;
    arena->block_size = block_size > 0 ? (size_t)block_size
                                       : (size_t)TG3__ARENA_DEFAULT_BLOCK_SIZE;
    arena->memory_budget = memory_budget > 0 ? (size_t)memory_budget
                                             : (size_t)TINYGLTF3_MAX_MEMORY_BYTES;
    arena->max_single_alloc = (size_t)max_single_alloc;
}

/* The allocator callbacks of a parse: the user's, or malloc/realloc/free.
 * Outside the verified core, which only calls through the result. */
static void tg3__select_allocator(const tg3_parse_options *options, tg3_allocator *out) {
    if (options && options->memory.allocator.alloc) {
        *out = options->memory.allocator;
    } else {
        out->alloc = tg3__default_alloc;
        out->realloc = tg3__default_realloc;
        out->free = tg3__default_free;
        out->user_data = NULL;
    }
}

static void tg3__zero(void *p, size_t n);

/* Verified core: allocates and initialises an arena. */
static tg3_arena *tg3__arena_create(const tg3_memory_config *config, const tg3_allocator *alloc) {
    tg3_arena *arena;
    arena = (tg3_arena *)alloc->alloc(sizeof(tg3_arena), alloc->user_data);
    if (!arena) return NULL;
    tg3__zero(arena, sizeof(*arena));
    TINYGLTF3_MEMCPY(&arena->alloc, alloc, sizeof(*alloc));
    tg3__arena_init(arena, config->memory_budget, config->max_single_alloc,
                    config->arena_block_size);
    return arena;
}

static tg3__arena_block *tg3__arena_new_block(tg3_arena *arena, size_t min_size) {
    size_t cap = arena->block_size;
    void *raw;
    tg3__arena_block *block;
    if (cap < min_size) cap = min_size;
    if (arena->max_single_alloc && cap > arena->max_single_alloc) return NULL;
    /* Budget check without wrapping: cap can be attacker-influenced (array
     * counts), so every addition is done as a guarded subtraction. */
    {
        const size_t hdr = sizeof(tg3__arena_block);
        if (arena->memory_budget < hdr) return NULL;
        if (cap > arena->memory_budget - hdr) return NULL;
        if (arena->total_allocated > arena->memory_budget - hdr - cap) return NULL;
    }
    if (sizeof(tg3__arena_block) > SIZE_MAX - cap) return NULL;

    raw = arena->alloc.alloc(sizeof(tg3__arena_block) + cap, arena->alloc.user_data);
    if (!raw) return NULL;
    block = (tg3__arena_block *)raw;
    block->next = NULL;
    block->base = &((uint8_t *)raw)[sizeof(tg3__arena_block)];
    block->used = 0;
    block->capacity = cap;
    arena->total_allocated += sizeof(tg3__arena_block) + cap;

    if (arena->current) arena->current->next = block;
    else arena->head = block;
    arena->current = block;
    return block;
}

static void *tg3__arena_alloc(tg3_arena *arena, size_t size) {
    tg3__arena_block *block;
    void *ptr;
    if (!arena || size == 0) return NULL;
    if (arena->max_single_alloc && size > arena->max_single_alloc) return NULL;
    if (size > SIZE_MAX - (TG3__ARENA_ALIGNMENT - 1u)) return NULL;
    size = (size + (TG3__ARENA_ALIGNMENT - 1u)) & ~(size_t)(TG3__ARENA_ALIGNMENT - 1u);
    block = arena->current;
    if (!block || block->used > block->capacity || size > block->capacity - block->used) {
        block = tg3__arena_new_block(arena, size);
        if (!block) return NULL;
    }
    ptr = &block->base[block->used];
    block->used += size;
    return ptr;
}

static char *tg3__arena_strdup(tg3_arena *arena, const char *s, size_t len) {
    char *dst;
    if (!s) return NULL;
    dst = (char *)tg3__arena_alloc(arena, len + 1);
    if (!dst) return NULL;
    if (len > 0) TINYGLTF3_MEMCPY(dst, s, len);
    dst[len] = '\0';
    return dst;
}

static void tg3__arena_destroy(tg3_arena *arena) {
    tg3__arena_block *block;
    tg3__arena_block *next;
    if (!arena) return;
    block = arena->head;
    while (block) {
        next = block->next;
        arena->alloc.free(block, sizeof(tg3__arena_block) + block->capacity,
                          arena->alloc.user_data);
        block = next;
    }
    arena->alloc.free(arena, sizeof(*arena), arena->alloc.user_data);
}

/* Allocation of the error stack's own memory: the formal model treats these two
 * as allocator primitives. */
static void *tg3__sys_alloc(size_t size) { return TINYGLTF3_MALLOC(size); }
static void tg3__sys_free(void *ptr) { TINYGLTF3_FREE(ptr); }

/* Message blocks owned by an error stack: every formatted message is copied
 * here, so it outlives both the parse and tg3_model_free(). Blocks are never
 * moved, so the pointers stored in tg3_error_entry::message stay valid
 * until tg3_error_stack_free(). */
#define TG3__MSG_BLOCK_SIZE 4096u

/* Entries kept at most: the entry array stays below 4 GiB and its capacity
 * never wraps. Later errors still set has_error and error_count. */
#define TG3__MAX_ERROR_ENTRIES 67108864u

typedef struct tg3__msg_block {
    struct tg3__msg_block *next;
    size_t                 used;
    size_t                 cap;
    char                   data[];
} tg3__msg_block;

/* Copy `len` bytes of `s` into the stack's message pool. Returns the stable
 * pointer, or NULL when the allocation fails. */
static char *tg3__error_store_msg(tg3_error_stack *es, const char *s, size_t len) {
    tg3__msg_block *b = (tg3__msg_block *)es->owned_messages;
    char *dst;
    if (!b || b->cap - b->used < len + 1u) {
        size_t cap = TG3__MSG_BLOCK_SIZE;
        tg3__msg_block *nb;
        if (len + 1u > cap) cap = len + 1u;
        nb = (tg3__msg_block *)tg3__sys_alloc(sizeof(tg3__msg_block) + cap);
        if (!nb) return NULL;
        nb->next = b;
        nb->used = 0;
        nb->cap = cap;
        es->owned_messages = nb;
        b = nb;
    }
    dst = &b->data[b->used];
    if (len > 0) TINYGLTF3_MEMCPY(dst, s, len);
    dst[len] = '\0';
    b->used += len + 1u;
    return dst;
}

/* Make room for one more entry; 0 if there is none. */
static int32_t tg3__error_reserve(tg3_error_stack *es) {
    uint32_t new_cap;
    tg3_error_entry *new_entries;
    if (es->count < es->capacity) return 1;
    if (es->capacity >= TG3__MAX_ERROR_ENTRIES) return 0;
    new_cap = es->capacity ? es->capacity * 2u : 16u;
    new_entries = (tg3_error_entry *)tg3__sys_alloc((size_t)new_cap * sizeof(tg3_error_entry));
    if (!new_entries) return 0;
    if (es->count > 0) TINYGLTF3_MEMCPY(new_entries, es->entries, (size_t)es->count * sizeof(tg3_error_entry));
    tg3__sys_free(es->entries);
    es->entries = new_entries;
    es->capacity = new_cap;
    return 1;
}

/* Verified core of tg3__error_push. The pointers are stored, not followed. */
static void tg3__error_record(tg3_error_stack *es, tg3_severity sev,
                              tg3_error_code code, const char *msg,
                              const char *json_path, int64_t byte_offset) {
    tg3_error_entry *entry;
    int32_t ok;
    if (!es) return;
    if (sev == TG3_SEVERITY_ERROR) {
        es->has_error = 1;
        es->error_count += 1u;
    }
    ok = tg3__error_reserve(es);
    if (!ok) return;
    entry = &es->entries[es->count];
    entry->severity = sev;
    entry->code = code;
    entry->message = msg;
    entry->json_path = json_path;
    entry->byte_offset = byte_offset;
    es->count += 1u;
}

/* Verified core of tg3__error_pushf: record the formatted message
 * of length `n` in buf[0 .. size). */
static void tg3__error_record_text(tg3_error_stack *es, tg3_severity sev,
                                   tg3_error_code code, const char *json_path,
                                   const char *buf, size_t size, int32_t n) {
    size_t len = 0;
    const char *msg;
    if (!es) return;
    if (n > 0) len = (size_t)n;
    if (len >= size) len = size - 1u;
    msg = tg3__error_store_msg(es, buf, len);
    if (!msg) msg = "(error message unavailable)";
    tg3__error_record(es, sev, code, msg, json_path, -1);
}

static void tg3__error_push(tg3_error_stack *es, tg3_severity sev,
                            tg3_error_code code, const char *msg,
                            const char *json_path, int64_t byte_offset) {
    tg3__error_record(es, sev, code, msg, json_path, byte_offset);
}

TG3__PRINTF_FORMAT(6, 7)
static void tg3__error_pushf(tg3_error_stack *es, tg3_arena *arena,
                             tg3_severity sev, tg3_error_code code,
                             const char *json_path, const char *fmt, ...) {
    char buf[1024];
    int n;
    va_list ap;
    /* The message goes to the error stack's own pool, never into the arena:
     * diagnostics must not change the memory the model is built in (the formal
     * model treats this function as having no effect on it). */
    (void)arena;
    if (!es) return;
    va_start(ap, fmt);
    n = tg3__format_error(buf, sizeof(buf), fmt, ap);
    va_end(ap);
    tg3__error_record_text(es, sev, code, json_path, buf, sizeof(buf), n);
}

TINYGLTF3_API int32_t tg3_errors_has_error(const tg3_error_stack *es) { return es ? es->has_error : 0; }
TINYGLTF3_API uint32_t tg3_errors_count(const tg3_error_stack *es) { return es ? es->count : 0; }
TINYGLTF3_API const tg3_error_entry *tg3_errors_get(const tg3_error_stack *es, uint32_t index) {
    if (!es || index >= es->count) return NULL;
    return &es->entries[index];
}
TINYGLTF3_API void tg3_error_stack_init(tg3_error_stack *es) {
    if (!es) return;
    tg3__zero(es, sizeof(*es));
}
TINYGLTF3_API void tg3_error_stack_free(tg3_error_stack *es) {
    tg3__msg_block *b;
    if (!es) return;
    b = (tg3__msg_block *)es->owned_messages;
    while (b) {
        tg3__msg_block *next = b->next;
        tg3__sys_free(b);
        b = next;
    }
    tg3__sys_free(es->entries);
    tg3__zero(es, sizeof(*es));
}

TINYGLTF3_API void tg3_parse_options_init(tg3_parse_options *options) {
    if (!options) return;
    tg3__zero(options, sizeof(*options));
    options->required_sections = TG3_REQUIRE_VERSION;
    options->strictness = TG3_PERMISSIVE;
    options->memory.memory_budget = TINYGLTF3_MAX_MEMORY_BYTES;
    options->memory.arena_block_size = TG3__ARENA_DEFAULT_BLOCK_SIZE;
    options->max_external_file_size = 0;
    options->validate_indices = 1;
    options->validate_ranges = 1;
}

TINYGLTF3_API void tg3_write_options_init(tg3_write_options *options) {
    if (!options) return;
    tg3__zero(options, sizeof(*options));
    options->pretty_print = 1;
    options->memory.memory_budget = TINYGLTF3_MAX_MEMORY_BYTES;
    options->memory.arena_block_size = TG3__ARENA_DEFAULT_BLOCK_SIZE;
}

TINYGLTF3_API int32_t tg3_component_size(int32_t component_type) {
    switch (component_type) {
        case TG3_COMPONENT_TYPE_BYTE:
        case TG3_COMPONENT_TYPE_UNSIGNED_BYTE: return 1;
        case TG3_COMPONENT_TYPE_SHORT:
        case TG3_COMPONENT_TYPE_UNSIGNED_SHORT: return 2;
        case TG3_COMPONENT_TYPE_INT:
        case TG3_COMPONENT_TYPE_UNSIGNED_INT:
        case TG3_COMPONENT_TYPE_FLOAT: return 4;
        case TG3_COMPONENT_TYPE_DOUBLE: return 8;
        default: return -1;
    }
}

TINYGLTF3_API int32_t tg3_num_components(int32_t type) {
    switch (type) {
        case TG3_TYPE_SCALAR: return 1;
        case TG3_TYPE_VEC2: return 2;
        case TG3_TYPE_VEC3: return 3;
        case TG3_TYPE_VEC4: return 4;
        case TG3_TYPE_MAT2: return 4;
        case TG3_TYPE_MAT3: return 9;
        case TG3_TYPE_MAT4: return 16;
        default: return -1;
    }
}

TINYGLTF3_API int32_t tg3_accessor_byte_stride(const tg3_accessor *accessor, const tg3_buffer_view *bv) {
    int32_t comp;
    int32_t num;
    if (bv && bv->byte_stride > 0) return (int32_t)bv->byte_stride;
    comp = tg3_component_size(accessor->component_type);
    num = tg3_num_components(accessor->type);
    if (comp < 0 || num < 0) return -1;
    return comp * num;
}

/* Verified core: string comparison by pointer. The public by-value entry
 * points below are thin wrappers; keeping the core pointer-based avoids
 * struct-by-value ABI modelling in formal/GlTF/C (see formal/README.md). */
static int32_t tg3__str_eq(const tg3_str *a, const tg3_str *b) {
    if (a->len != b->len) return 0;
    if (a->len == 0) return 1;
    return TINYGLTF3_MEMCMP(a->data, b->data, a->len) == 0 ? 1 : 0;
}

TINYGLTF3_API int32_t tg3_str_equals(tg3_str a, tg3_str b) {
    return tg3__str_eq(&a, &b);
}

TINYGLTF3_API int32_t tg3_gltf_version_supported(const char *version, uint32_t len) {
    uint32_t i;
    /* "2.<digits>": any 2.x minor version is accepted (glTF minor versions
     * are backward compatible). */
    if (!version || len < 3) return 0;
    if (version[0] != '2' || version[1] != '.') return 0;
    for (i = 2; i < len; ++i) {
        if (version[i] < '0' || version[i] > '9') return 0;
    }
    return 1;
}

static int32_t tg3__str_eq_cstr(const tg3_str *a, const char *b) {
    uint32_t blen;
    if (!b) return a->len == 0 ? 1 : 0;
    blen = (uint32_t)TINYGLTF3_STRLEN(b);
    if (a->len != blen) return 0;
    if (a->len == 0) return 1;
    return TINYGLTF3_MEMCMP(a->data, b, a->len) == 0 ? 1 : 0;
}

TINYGLTF3_API int32_t tg3_str_equals_cstr(tg3_str a, const char *b) {
    return tg3__str_eq_cstr(&a, b);
}

static int tg3__b64_decode_char(unsigned char c) {
    if (c >= 'A' && c <= 'Z') return c - 'A';
    if (c >= 'a' && c <= 'z') return c - 'a' + 26;
    if (c >= '0' && c <= '9') return c - '0' + 52;
    if (c == '+') return 62;
    if (c == '/') return 63;
    return -1;
}

/* Verified core: decoded length of `n` base64 characters after `=` padding
 * has been stripped: `n * 3 / 4`. */
static size_t tg3__b64_decoded_len(size_t n) {
    return (n * 3u) / 4u;
}

/* Verified core: decode `input_len` base64 characters into `out` (capacity
 * `out_cap`), skipping characters outside the alphabet. Returns the number of
 * bytes written. No allocation, no globals. */
static size_t tg3__b64_decode_into(const char *input, size_t input_len,
                                   uint8_t *out, size_t out_cap) {
    size_t i;
    size_t j = 0;
    uint32_t accum = 0;
    int bits = 0;
    for (i = 0; i < input_len; ++i) {
        int val = tg3__b64_decode_char((unsigned char)input[i]);
        if (val < 0) continue;
        accum = (accum << 6) | (uint32_t)val;
        bits += 6;
        if (bits >= 8) {
            bits -= 8;
            if (j < out_cap) out[j] = (uint8_t)((accum >> bits) & 0xFFu);
            j += 1u;
        }
    }
    return j;
}

/* Length of `input` without trailing '=' padding (verified core). */
static size_t tg3__b64_trim_len(const char *input, size_t input_len) {
    size_t n = input_len;
    while (n > 0u && input[n - 1u] == '=') n = n - 1u;
    return n;
}

static uint8_t *tg3__b64_decode(const char *input, size_t input_len, size_t *out_len, tg3_arena *arena) {
    uint8_t *out;
    size_t decoded_len;
    size_t decoded;
    if (input_len == 0) {
        *out_len = 0;
        return NULL;
    }
    input_len = tg3__b64_trim_len(input, input_len);
    decoded_len = tg3__b64_decoded_len(input_len);
    out = (uint8_t *)tg3__arena_alloc(arena, decoded_len + 1u);
    if (!out) {
        *out_len = 0;
        return NULL;
    }
    decoded = tg3__b64_decode_into(input, input_len, out, decoded_len);
    *out_len = decoded;
    return out;
}

TINYGLTF3_API int32_t tg3_is_data_uri(const char *uri, uint32_t len) {
    return (uri && len >= 5u && TINYGLTF3_MEMCMP(uri, "data:", 5) == 0) ? 1 : 0;
}

typedef struct tg3__data_uri_result {
    const char *data_start;
    size_t data_len;
    char mime_type[64];
} tg3__data_uri_result;

static int tg3__parse_data_uri(const char *uri, uint32_t uri_len, tg3__data_uri_result *result) {
    size_t p;
    size_t end;
    size_t semi;
    size_t mime_len;
    size_t i;
    if (!uri || uri_len < 5u || TINYGLTF3_MEMCMP(uri, "data:", 5) != 0) return 0;
    p = 5u;
    end = (size_t)uri_len;
    semi = p;
    while (semi < end && uri[semi] != ';') ++semi;
    if (semi >= end) return 0;
    mime_len = semi - p;
    if (mime_len >= 64u) mime_len = 63u;
    for (i = 0; i < mime_len; ++i) result->mime_type[i] = uri[p + i];
    result->mime_type[mime_len] = '\0';
    p = semi + 1u;
    if (end - p < 7u || TINYGLTF3_MEMCMP(&uri[p], "base64,", 7) != 0) return 0;
    p += 7u;
    result->data_start = &uri[p];
    result->data_len = end - p;
    return 1;
}

static uint8_t *tg3__decode_data_uri(tg3_arena *arena, const char *uri, uint32_t uri_len,
                                     size_t *out_len, char *out_mime, size_t out_mime_cap) {
    tg3__data_uri_result *dr;
    size_t mlen;
    size_t i;
    int parsed;
    uint8_t *decoded;
    dr = (tg3__data_uri_result *)tg3__arena_alloc(arena, sizeof(tg3__data_uri_result));
    if (!dr) {
        *out_len = 0;
        return NULL;
    }
    parsed = tg3__parse_data_uri(uri, uri_len, dr);
    if (!parsed) {
        *out_len = 0;
        return NULL;
    }
    if (out_mime && out_mime_cap > 0) {
        mlen = TINYGLTF3_STRLEN(dr->mime_type);
        if (mlen >= out_mime_cap) mlen = out_mime_cap - 1u;
        for (i = 0; i < mlen; ++i) out_mime[i] = dr->mime_type[i];
        out_mime[mlen] = '\0';
    }
    decoded = tg3__b64_decode(dr->data_start, dr->data_len, out_len, arena);
    return decoded;
}

#if defined(TINYGLTF3_ENABLE_FS) && !defined(TINYGLTF3_NO_STDLIB)
static int32_t tg3__fs_file_exists(const char *path, uint32_t path_len, void *ud) {
    FILE *fp;
    (void)path_len; (void)ud;
    fp = fopen(path, "rb");
    if (!fp) return 0;
    fclose(fp);
    return 1;
}

static int32_t tg3__fs_read_file(uint8_t **out_data, uint64_t *out_size,
                                 const char *path, uint32_t path_len, void *ud) {
    FILE *fp;
    long size;
    uint8_t *data;
    size_t nread;
    (void)path_len; (void)ud;
    *out_data = NULL;
    *out_size = 0;
    fp = fopen(path, "rb");
    if (!fp) return 0;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return 0; }
    size = ftell(fp);
    if (size < 0) { fclose(fp); return 0; }
    if (fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return 0; }
    data = (uint8_t *)TINYGLTF3_MALLOC((size_t)size);
    if (!data) { fclose(fp); return 0; }
    nread = fread(data, 1, (size_t)size, fp);
    fclose(fp);
    if (nread != (size_t)size) { TINYGLTF3_FREE(data); return 0; }
    *out_data = data;
    *out_size = (uint64_t)size;
    return 1;
}

static void tg3__fs_free_file(uint8_t *data, uint64_t size, void *ud) {
    (void)size; (void)ud; TINYGLTF3_FREE(data);
}

static int32_t tg3__fs_write_file(const char *path, uint32_t path_len,
                                  const uint8_t *data, uint64_t size, void *ud) {
    FILE *fp;
    size_t nwritten;
    (void)path_len; (void)ud;
    fp = fopen(path, "wb");
    if (!fp) return 0;
    nwritten = fwrite(data, 1, (size_t)size, fp);
    fclose(fp);
    return nwritten == (size_t)size ? 1 : 0;
}

static void tg3__set_default_fs(tg3_fs_callbacks *fs) {
    if (!fs->read_file) fs->read_file = tg3__fs_read_file;
    if (!fs->free_file) fs->free_file = tg3__fs_free_file;
    if (!fs->file_exists) fs->file_exists = tg3__fs_file_exists;
    if (!fs->write_file) fs->write_file = tg3__fs_write_file;
}
#endif

/* Verified core: clears an object of the model. Compilers turn the loop back
 * into a memset. */
static void tg3__zero(void *p, size_t n) {
    uint8_t *b = (uint8_t *)p;
    size_t i;
    for (i = 0; i < n; ++i) b[i] = 0;
}

static void tg3__model_init(tg3_model *model) {
    tg3__zero(model, sizeof(*model));
    model->default_scene = -1;
}

static int tg3__json_is_number(const tg3json_value *v) {
    return v && (v->type == TG3JSON_INT || v->type == TG3JSON_REAL);
}

static int tg3__json_number_to_int32(const tg3json_value *v, int32_t *out) {
    double real;
    int32_t converted;
    if (!tg3__json_is_number(v) || !out) return 0;
    if (v->type == TG3JSON_INT) {
        if (v->u.integer < INT32_MIN || v->u.integer > INT32_MAX) return 0;
        *out = (int32_t)v->u.integer;
        return 1;
    }
    real = v->u.real;
    if (!tg3__isfinite(real) || real < (double)INT32_MIN || real > (double)INT32_MAX) {
        return 0;
    }
    converted = (int32_t)real;
    if ((double)converted != real) return 0;
    *out = converted;
    return 1;
}

static int tg3__json_number_to_uint64(const tg3json_value *v, uint64_t *out) {
    double real;
    uint64_t converted;
    /* Doubles have a 53-bit mantissa, so 2^64 itself rounds up and would be UB
       on cast to uint64_t. Cap at the largest representable value strictly
       below 2^64 (== 2^64 - 2^11). */
    const double max_safe_uint64_real = 18446744073709549568.0;
    if (!tg3__json_is_number(v) || !out) return 0;
    if (v->type == TG3JSON_INT) {
        if (v->u.integer < 0) return 0;
        *out = (uint64_t)v->u.integer;
        return 1;
    }
    real = v->u.real;
    if (!tg3__isfinite(real) || real < 0.0 || real > max_safe_uint64_real) {
        return 0;
    }
    converted = (uint64_t)real;
    if ((double)converted != real) return 0;
    *out = converted;
    return 1;
}

static double tg3__json_number_to_double(const tg3json_value *v) {
    if (!v) return 0.0;
    if (v->type == TG3JSON_INT) return (double)v->u.integer;
    if (v->type == TG3JSON_REAL) return v->u.real;
    return 0.0;
}

static int tg3__json_is_object(const tg3json_value *v) { return v && v->type == TG3JSON_OBJECT; }
static int tg3__json_is_array(const tg3json_value *v) { return v && v->type == TG3JSON_ARRAY; }

static int tg3__u64_fits_size(uint64_t v) {
#if SIZE_MAX < UINT64_MAX
    return v <= (uint64_t)SIZE_MAX;
#else
    (void)v;
    return 1;
#endif
}

static int tg3__json_has(const tg3json_value *o, const char *key) {
    return tg3json_object_get(o, key) ? 1 : 0;
}

static const tg3json_value *tg3__json_get(const tg3json_value *o, const char *key) {
    return tg3json_object_get(o, key);
}

/* Report an error found while building the model, and record it in the context. */
#define TG3__CTX_ERROR(ctx, code, msg, json_path) \
    do { \
        (ctx)->has_error = 1; \
        tg3__error_push((ctx)->errors, TG3_SEVERITY_ERROR, (code), (msg), (json_path), -1); \
    } while (0)
#define TG3__CTX_ERRORF(ctx, code, json_path, ...) \
    do { \
        (ctx)->has_error = 1; \
        tg3__error_pushf((ctx)->errors, (ctx)->arena, TG3_SEVERITY_ERROR, (code), \
                         (json_path), __VA_ARGS__); \
    } while (0)

/* Array element counts are stored in uint32_t fields and multiplied by the
 * element size before allocation: reject counts that cannot be represented or
 * whose byte size would overflow size_t. */
static int tg3__array_count_ok(tg3__parse_ctx *ctx, size_t count, size_t elem_size,
                               const char *what) {
    if (count > (size_t)UINT32_MAX || (elem_size > 0u && count > SIZE_MAX / elem_size)) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_OUT_OF_MEMORY,
                        NULL, "'%s' array has too many elements", what);
        return 0;
    }
    return 1;
}

/* Record that part of the model could not be allocated. Reported once: later
 * allocations are likely to fail as well. */
static void tg3__ctx_out_of_memory(tg3__parse_ctx *ctx, const char *json_path) {
    if (ctx->out_of_memory) return;
    ctx->out_of_memory = 1;
    TG3__CTX_ERROR(ctx, TG3_ERR_OUT_OF_MEMORY, "Out of memory while building the model", json_path);
}

/* Arena allocation for model data; a failure is recorded in the context.
 * NULL without a recorded failure means size == 0. */
static void *tg3__ctx_alloc(tg3__parse_ctx *ctx, size_t size, const char *json_path) {
    void *ptr;
    if (size == 0) return NULL;
    ptr = tg3__arena_alloc(ctx->arena, size);
    if (!ptr) tg3__ctx_out_of_memory(ctx, json_path);
    return ptr;
}

/* Store an arena copy of a string in *out (empty when s is NULL); a failure is
 * recorded in the context and leaves *out empty. */
static void tg3__ctx_str(tg3__parse_ctx *ctx, const char *s, uint32_t len, tg3_str *out) {
    const char *dst;
    out->data = NULL;
    out->len = 0;
    if (!s) return;
    dst = tg3__arena_strdup(ctx->arena, s, len);
    if (!dst) {
        tg3__ctx_out_of_memory(ctx, NULL);
        return;
    }
    out->data = dst;
    out->len = len;
}

static int tg3__parse_string(tg3__parse_ctx *ctx, const tg3json_value *o, const char *key,
                             tg3_str *out, int required, const char *parent) {
    const tg3json_value *it = tg3__json_get(o, key);
    if (!it) {
        if (required) {
            TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_MISSING_FIELD,
                            parent, "Missing required field '%s'", key);
            return 0;
        }
        out->data = NULL;
        out->len = 0;
        return 1;
    }
    if (it->type != TG3JSON_STRING) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH,
                        parent, "Field '%s' must be a string", key);
        return 0;
    }
    tg3__ctx_str(ctx, it->u.string.ptr, (uint32_t)it->u.string.len, out);
    return out->data != NULL || it->u.string.len == 0;
}

static int tg3__parse_int(tg3__parse_ctx *ctx, const tg3json_value *o, const char *key,
                          int32_t *out, int required, const char *parent) {
    const tg3json_value *it = tg3__json_get(o, key);
    int converted;
    if (!it) {
        if (required) {
            TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_MISSING_FIELD,
                            parent, "Missing required field '%s'", key);
            return 0;
        }
        return 1;
    }
    if (!tg3__json_is_number(it)) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH,
                        parent, "Field '%s' must be a number", key);
        return 0;
    }
    converted = tg3__json_number_to_int32(it, out);
    if (!converted) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH,
                        parent, "Field '%s' must be a finite int32-valued number", key);
        return 0;
    }
    return 1;
}

static int tg3__parse_uint64(tg3__parse_ctx *ctx, const tg3json_value *o, const char *key,
                             uint64_t *out, int required, const char *parent) {
    const tg3json_value *it = tg3__json_get(o, key);
    int converted;
    if (!it) {
        if (required) {
            TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_MISSING_FIELD,
                            parent, "Missing required field '%s'", key);
            return 0;
        }
        return 1;
    }
    if (!tg3__json_is_number(it)) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH,
                        parent, "Field '%s' must be a number", key);
        return 0;
    }
    converted = tg3__json_number_to_uint64(it, out);
    if (!converted) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH,
                        parent, "Field '%s' must be a finite uint64-valued number", key);
        return 0;
    }
    return 1;
}

static int tg3__parse_double(tg3__parse_ctx *ctx, const tg3json_value *o, const char *key,
                             double *out, int required, const char *parent) {
    const tg3json_value *it = tg3__json_get(o, key);
    if (!it) {
        if (required) {
            TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_MISSING_FIELD,
                            parent, "Missing required field '%s'", key);
            return 0;
        }
        return 1;
    }
    if (!tg3__json_is_number(it)) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH,
                        parent, "Field '%s' must be a number", key);
        return 0;
    }
    *out = tg3__json_number_to_double(it);
    return 1;
}

static int tg3__parse_bool(tg3__parse_ctx *ctx, const tg3json_value *o, const char *key,
                           int32_t *out, int required, const char *parent) {
    const tg3json_value *it = tg3__json_get(o, key);
    if (!it) {
        if (required) {
            TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_MISSING_FIELD,
                            parent, "Missing required field '%s'", key);
            return 0;
        }
        return 1;
    }
    if (it->type != TG3JSON_BOOL) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH,
                        parent, "Field '%s' must be a boolean", key);
        return 0;
    }
    *out = it->u.boolean ? 1 : 0;
    return 1;
}

static int tg3__parse_number_array(tg3__parse_ctx *ctx, const tg3json_value *o, const char *key,
                                   const double **out, uint32_t *out_count,
                                   int required, const char *parent) {
    const tg3json_value *it = tg3__json_get(o, key);
    size_t count;
    size_t i;
    double *arr;
    int ok;
    if (!it) {
        if (required) {
            TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_MISSING_FIELD,
                            parent, "Missing required field '%s'", key);
            return 0;
        }
        *out = NULL;
        *out_count = 0;
        return 1;
    }
    if (!tg3__json_is_array(it)) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH,
                        parent, "Field '%s' must be an array", key);
        return 0;
    }
    count = tg3json_array_size(it);
    if (count == 0) {
        *out = NULL;
        *out_count = 0;
        return 1;
    }
    ok = tg3__array_count_ok(ctx, count, sizeof(double), key);
    if (!ok) return 0;
    arr = (double *)tg3__ctx_alloc(ctx, count * sizeof(double), parent);
    if (!arr) return 0;
    for (i = 0; i < count; ++i) {
        const tg3json_value *item = tg3json_array_get(it, i);
        if (!tg3__json_is_number(item)) {
            TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH, parent,
                            "Field '%s' element %u must be a number",
                            key, (unsigned)i);
            return 0;
        }
        arr[i] = tg3__json_number_to_double(item);
    }
    *out = arr;
    *out_count = (uint32_t)count;
    return 1;
}

static int tg3__parse_int_array(tg3__parse_ctx *ctx, const tg3json_value *o, const char *key,
                                const int32_t **out, uint32_t *out_count,
                                int required, const char *parent) {
    const tg3json_value *it = tg3__json_get(o, key);
    size_t count;
    size_t i;
    int32_t *arr;
    int ok;
    if (!it) {
        if (required) {
            TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_MISSING_FIELD,
                            parent, "Missing required field '%s'", key);
            return 0;
        }
        *out = NULL;
        *out_count = 0;
        return 1;
    }
    if (!tg3__json_is_array(it)) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH,
                        parent, "Field '%s' must be an array", key);
        return 0;
    }
    count = tg3json_array_size(it);
    if (count == 0) {
        *out = NULL;
        *out_count = 0;
        return 1;
    }
    ok = tg3__array_count_ok(ctx, count, sizeof(int32_t), key);
    if (!ok) return 0;
    arr = (int32_t *)tg3__ctx_alloc(ctx, count * sizeof(int32_t), parent);
    if (!arr) return 0;
    for (i = 0; i < count; ++i) {
        const tg3json_value *item = tg3json_array_get(it, i);
        ok = tg3__json_number_to_int32(item, &arr[i]); /* 0 when item is NULL */
        if (!ok) {
            TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH, parent,
                            "Field '%s' element %u must be a finite int32-valued number",
                            key, (unsigned)i);
            return 0;
        }
    }
    *out = arr;
    *out_count = (uint32_t)count;
    return 1;
}

static void tg3__parse_number_to_fixed(const tg3json_value *o, const char *key,
                                       double *out, uint32_t max_count) {
    const tg3json_value *it = tg3__json_get(o, key);
    size_t count;
    size_t i;
    if (!tg3__json_is_array(it)) return;
    count = tg3json_array_size(it);
    if (count > max_count) count = max_count;
    for (i = 0; i < count; ++i) {
        const tg3json_value *item = tg3json_array_get(it, i);
        if (!item) continue;
        out[i] = tg3__json_number_to_double(item);
    }
}

static int tg3__parse_string_array(tg3__parse_ctx *ctx, const tg3json_value *o, const char *key,
                                   const tg3_str **out, uint32_t *out_count,
                                   int required, const char *parent) {
    const tg3json_value *it = tg3__json_get(o, key);
    size_t count;
    size_t i;
    tg3_str *arr;
    int ok;
    if (!it) {
        if (required) {
            TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_MISSING_FIELD,
                            parent, "Missing required field '%s'", key);
            return 0;
        }
        *out = NULL;
        *out_count = 0;
        return 1;
    }
    if (!tg3__json_is_array(it)) return 0;
    count = tg3json_array_size(it);
    if (count == 0) {
        *out = NULL;
        *out_count = 0;
        return 1;
    }
    ok = tg3__array_count_ok(ctx, count, sizeof(tg3_str), key);
    if (!ok) return 0;
    arr = (tg3_str *)tg3__ctx_alloc(ctx, count * sizeof(tg3_str), parent);
    if (!arr) return 0;
    for (i = 0; i < count; ++i) {
        const tg3json_value *item = tg3json_array_get(it, i);
        if (!item || item->type != TG3JSON_STRING) {
            arr[i].data = NULL;
            arr[i].len = 0;
            continue;
        }
        tg3__ctx_str(ctx, item->u.string.ptr, (uint32_t)item->u.string.len, &arr[i]);
    }
    *out = arr;
    *out_count = (uint32_t)count;
    return 1;
}

static void tg3__json_to_value(tg3__parse_ctx *ctx, const tg3json_value *j, tg3_value *out) {
    size_t count;
    size_t i;
    int ok;
    tg3__zero(out, sizeof(*out)); /* TG3_VALUE_NULL */
    if (!j) return;
    if (j->type == TG3JSON_BOOL) {
        out->type = TG3_VALUE_BOOL;
        out->bool_val = j->u.boolean ? 1 : 0;
    } else if (j->type == TG3JSON_INT) {
        out->type = TG3_VALUE_INT;
        out->int_val = j->u.integer;
    } else if (j->type == TG3JSON_REAL) {
        out->type = TG3_VALUE_REAL;
        out->real_val = j->u.real;
    } else if (j->type == TG3JSON_STRING) {
        out->type = TG3_VALUE_STRING;
        tg3__ctx_str(ctx, j->u.string.ptr, (uint32_t)j->u.string.len, &out->string_val);
    } else if (j->type == TG3JSON_ARRAY) {
        tg3_value *arr;
        out->type = TG3_VALUE_ARRAY;
        count = tg3json_array_size(j);
        if (count == 0) return;
        ok = tg3__array_count_ok(ctx, count, sizeof(tg3_value), "extras");
        if (!ok) return;
        arr = (tg3_value *)tg3__ctx_alloc(ctx, count * sizeof(tg3_value), "extras");
        if (!arr) return;
        for (i = 0; i < count; ++i) tg3__json_to_value(ctx, tg3json_array_get(j, i), &arr[i]);
        out->array_data = arr;
        out->array_count = (uint32_t)count;
    } else if (j->type == TG3JSON_OBJECT) {
        tg3_kv_pair *pairs;
        out->type = TG3_VALUE_OBJECT;
        count = tg3json_object_size(j);
        if (count == 0) return;
        ok = tg3__array_count_ok(ctx, count, sizeof(tg3_kv_pair), "extras");
        if (!ok) return;
        pairs = (tg3_kv_pair *)tg3__ctx_alloc(ctx, count * sizeof(tg3_kv_pair), "extras");
        if (!pairs) return;
        for (i = 0; i < count; ++i) {
            const tg3json_object_entry *entry = tg3json_object_at(j, i);
            tg3__ctx_str(ctx, entry->key, (uint32_t)entry->key_len, &pairs[i].key);
            tg3__json_to_value(ctx, entry->value, &pairs[i].value);
        }
        out->object_data = pairs;
        out->object_count = (uint32_t)count;
    }
}

/* Not verified (JSON writer): keeps the source text of an extras or extensions
 * member. Only called with opts.store_original_json. */
static void tg3__store_original_json(tg3__parse_ctx *ctx, const tg3json_value *v, tg3_str *out) {
    size_t raw_len = 0;
    char *raw = tg3json_stringify(v, &raw_len);
    if (raw) {
        tg3__ctx_str(ctx, raw, (uint32_t)raw_len, out);
        TINYGLTF3_FREE(raw);
    } else {
        /* stringify only fails when it cannot allocate */
        tg3__ctx_out_of_memory(ctx, NULL);
    }
}

static void tg3__parse_extensions(tg3__parse_ctx *ctx, const tg3json_value *ext_it,
                                  tg3_extras_ext *ee) {
    size_t count = tg3json_object_size(ext_it);
    size_t i;
    tg3_extension *exts;
    int ok;
    if (count == 0) return;
    ok = tg3__array_count_ok(ctx, count, sizeof(tg3_extension), "extensions");
    if (!ok) return;
    exts = (tg3_extension *)tg3__ctx_alloc(ctx, count * sizeof(tg3_extension), "extensions");
    if (!exts) return;
    for (i = 0; i < count; ++i) {
        const tg3json_object_entry *entry = tg3json_object_at(ext_it, i);
        tg3__zero(&exts[i], sizeof(exts[i])); /* value: TG3_VALUE_NULL */
        tg3__ctx_str(ctx, entry->key, (uint32_t)entry->key_len, &exts[i].name);
        if (!ctx->opts.skip_extras_values) tg3__json_to_value(ctx, entry->value, &exts[i].value);
    }
    ee->extensions = exts;
    ee->extensions_count = (uint32_t)count;
}

static void tg3__parse_extras_and_extensions(tg3__parse_ctx *ctx, const tg3json_value *o,
                                             tg3_extras_ext *ee) {
    const tg3json_value *extras_it = tg3__json_get(o, "extras");
    const tg3json_value *ext_it = tg3__json_get(o, "extensions");
    const tg3json_value *idv = tg3__json_get(o, "id"); /* glTF 2.1 unique id */
    tg3__zero(ee, sizeof(*ee));
    if (extras_it) {
        if (!ctx->opts.skip_extras_values) {
            tg3_value *ev;
            ev = (tg3_value *)tg3__ctx_alloc(ctx, sizeof(tg3_value), "extras");
            if (ev) {
                tg3__json_to_value(ctx, extras_it, ev);
                ee->extras = ev;
            }
        }
        if (ctx->opts.store_original_json) tg3__store_original_json(ctx, extras_it, &ee->extras_json);
    }
    if (tg3__json_is_object(ext_it)) {
        tg3__parse_extensions(ctx, ext_it, ee);
        if (ctx->opts.store_original_json) tg3__store_original_json(ctx, ext_it, &ee->extensions_json);
    }
    if (idv && idv->type == TG3JSON_STRING) {
        tg3__ctx_str(ctx, idv->u.string.ptr, (uint32_t)idv->u.string.len, &ee->id);
    }
}

static void tg3__init_texture_info(tg3_texture_info *ti) { tg3__zero(ti, sizeof(*ti)); ti->index = -1; }
static void tg3__init_normal_texture_info(tg3_normal_texture_info *ti) { tg3__zero(ti, sizeof(*ti)); ti->index = -1; ti->scale = 1.0; }
static void tg3__init_occlusion_texture_info(tg3_occlusion_texture_info *ti) { tg3__zero(ti, sizeof(*ti)); ti->index = -1; ti->strength = 1.0; }
static void tg3__init_pbr(tg3_pbr_metallic_roughness *pbr) {
    tg3__zero(pbr, sizeof(*pbr));
    pbr->base_color_factor[0] = 1.0; pbr->base_color_factor[1] = 1.0;
    pbr->base_color_factor[2] = 1.0; pbr->base_color_factor[3] = 1.0;
    pbr->metallic_factor = 1.0; pbr->roughness_factor = 1.0;
    tg3__init_texture_info(&pbr->base_color_texture);
    tg3__init_texture_info(&pbr->metallic_roughness_texture);
}
static void tg3__init_node(tg3_node *n) {
    tg3__zero(n, sizeof(*n));
    n->camera = -1; n->skin = -1; n->mesh = -1; n->light = -1; n->emitter = -1;
    n->rotation[3] = 1.0; n->scale[0] = 1.0; n->scale[1] = 1.0; n->scale[2] = 1.0;
    n->matrix[0] = 1.0; n->matrix[5] = 1.0; n->matrix[10] = 1.0; n->matrix[15] = 1.0;
}

static int tg3__parse_asset(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_asset *asset) {
    tg3__zero(asset, sizeof(*asset));
    tg3__parse_string(ctx, o, "version", &asset->version, 0, "/asset");
    tg3__parse_string(ctx, o, "generator", &asset->generator, 0, "/asset");
    tg3__parse_string(ctx, o, "minVersion", &asset->min_version, 0, "/asset");
    tg3__parse_string(ctx, o, "copyright", &asset->copyright, 0, "/asset");
    tg3__parse_extras_and_extensions(ctx, o, &asset->ext);
    /* version validation */
    if (asset->version.data && asset->version.len > 0) {
        if (!tg3_gltf_version_supported(asset->version.data, asset->version.len)) {
            TG3__CTX_ERRORF(ctx, TG3_ERR_INVALID_VALUE, "/asset",
                            "Unsupported glTF version '%.*s' (expected 2.x)",
                            (int)asset->version.len, asset->version.data);
            return 0;
        }
    }
    return 1;
}

static int tg3__parse_texture_info(tg3__parse_ctx *ctx, const tg3json_value *o,
                                   const char *key, tg3_texture_info *ti) {
    const tg3json_value *it = tg3__json_get(o, key);
    tg3__init_texture_info(ti);
    if (!it) return 1;
    if (!tg3__json_is_object(it)) return 0;
    tg3__parse_int(ctx, it, "index", &ti->index, 0, key);
    tg3__parse_int(ctx, it, "texCoord", &ti->tex_coord, 0, key);
    tg3__parse_extras_and_extensions(ctx, it, &ti->ext);
    return 1;
}

static int tg3__parse_normal_texture_info(tg3__parse_ctx *ctx, const tg3json_value *o,
                                          const char *key, tg3_normal_texture_info *ti) {
    const tg3json_value *it = tg3__json_get(o, key);
    tg3__init_normal_texture_info(ti);
    if (!it) return 1;
    if (!tg3__json_is_object(it)) return 0;
    tg3__parse_int(ctx, it, "index", &ti->index, 0, key);
    tg3__parse_int(ctx, it, "texCoord", &ti->tex_coord, 0, key);
    tg3__parse_double(ctx, it, "scale", &ti->scale, 0, key);
    tg3__parse_extras_and_extensions(ctx, it, &ti->ext);
    return 1;
}

static int tg3__parse_occlusion_texture_info(tg3__parse_ctx *ctx, const tg3json_value *o,
                                             const char *key, tg3_occlusion_texture_info *ti) {
    const tg3json_value *it = tg3__json_get(o, key);
    tg3__init_occlusion_texture_info(ti);
    if (!it) return 1;
    if (!tg3__json_is_object(it)) return 0;
    tg3__parse_int(ctx, it, "index", &ti->index, 0, key);
    tg3__parse_int(ctx, it, "texCoord", &ti->tex_coord, 0, key);
    tg3__parse_double(ctx, it, "strength", &ti->strength, 0, key);
    tg3__parse_extras_and_extensions(ctx, it, &ti->ext);
    return 1;
}

static int tg3__accessor_type_from_string(const char *s, size_t len) {
    if (len == 6 && TINYGLTF3_MEMCMP(s, "SCALAR", 6) == 0) return TG3_TYPE_SCALAR;
    if (len == 4 && TINYGLTF3_MEMCMP(s, "VEC2", 4) == 0) return TG3_TYPE_VEC2;
    if (len == 4 && TINYGLTF3_MEMCMP(s, "VEC3", 4) == 0) return TG3_TYPE_VEC3;
    if (len == 4 && TINYGLTF3_MEMCMP(s, "VEC4", 4) == 0) return TG3_TYPE_VEC4;
    if (len == 4 && TINYGLTF3_MEMCMP(s, "MAT2", 4) == 0) return TG3_TYPE_MAT2;
    if (len == 4 && TINYGLTF3_MEMCMP(s, "MAT3", 4) == 0) return TG3_TYPE_MAT3;
    if (len == 4 && TINYGLTF3_MEMCMP(s, "MAT4", 4) == 0) return TG3_TYPE_MAT4;
    return -1;
}

static int tg3__parse_accessor_sparse(tg3__parse_ctx *ctx, const tg3json_value *o,
                                      tg3_accessor_sparse *sparse) {
    const tg3json_value *it = tg3__json_get(o, "sparse");
    tg3__zero(sparse, sizeof(*sparse));
    sparse->indices.buffer_view = -1;
    sparse->values.buffer_view = -1;
    if (!it) return 1;
    if (!tg3__json_is_object(it)) return 0;
    sparse->is_sparse = 1;
    tg3__parse_int(ctx, it, "count", &sparse->count, 1, "/sparse");
    {
        const tg3json_value *idx_it = tg3__json_get(it, "indices");
        if (tg3__json_is_object(idx_it)) {
            tg3__parse_int(ctx, idx_it, "bufferView", &sparse->indices.buffer_view, 1, "/sparse/indices");
            tg3__parse_int(ctx, idx_it, "componentType", &sparse->indices.component_type, 1, "/sparse/indices");
            tg3__parse_uint64(ctx, idx_it, "byteOffset", &sparse->indices.byte_offset, 0, "/sparse/indices");
            tg3__parse_extras_and_extensions(ctx, idx_it, &sparse->indices.ext);
        }
    }
    {
        const tg3json_value *val_it = tg3__json_get(it, "values");
        if (tg3__json_is_object(val_it)) {
            tg3__parse_int(ctx, val_it, "bufferView", &sparse->values.buffer_view, 1, "/sparse/values");
            tg3__parse_uint64(ctx, val_it, "byteOffset", &sparse->values.byte_offset, 0, "/sparse/values");
            tg3__parse_extras_and_extensions(ctx, val_it, &sparse->values.ext);
        }
    }
    tg3__parse_extras_and_extensions(ctx, it, &sparse->ext);
    return 1;
}

/* "type": compared in the JSON tree, so no copy is made. */
static int tg3__parse_accessor_type(tg3__parse_ctx *ctx, const tg3json_value *o, int32_t *out) {
    const tg3json_value *it = tg3__json_get(o, "type");
    if (!it) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_MISSING_FIELD,
                        "/accessor", "Missing required field '%s'", "type");
        return 0;
    }
    if (it->type != TG3JSON_STRING) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH,
                        "/accessor", "Field '%s' must be a string", "type");
        return 0;
    }
    if (it->u.string.ptr) *out = tg3__accessor_type_from_string(it->u.string.ptr, it->u.string.len);
    return 1;
}

static int tg3__parse_accessor(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_accessor *acc) {
    tg3__zero(acc, sizeof(*acc));
    acc->buffer_view = -1;
    acc->component_type = -1;
    acc->type = -1;
    tg3__parse_string(ctx, o, "name", &acc->name, 0, "/accessor");
    tg3__parse_int(ctx, o, "bufferView", &acc->buffer_view, 0, "/accessor");
    tg3__parse_uint64(ctx, o, "byteOffset", &acc->byte_offset, 0, "/accessor");
    tg3__parse_bool(ctx, o, "normalized", &acc->normalized, 0, "/accessor");
    tg3__parse_int(ctx, o, "componentType", &acc->component_type, 1, "/accessor");
    tg3__parse_uint64(ctx, o, "count", &acc->count, 1, "/accessor");
    tg3__parse_accessor_type(ctx, o, &acc->type);
    tg3__parse_number_array(ctx, o, "min", &acc->min_values, &acc->min_values_count, 0, "/accessor");
    tg3__parse_number_array(ctx, o, "max", &acc->max_values, &acc->max_values_count, 0, "/accessor");
    tg3__parse_accessor_sparse(ctx, o, &acc->sparse);
    tg3__parse_extras_and_extensions(ctx, o, &acc->ext);
    return 1;
}

/* Verified core: rejects URIs that could escape base_dir or smuggle a
 * different path through path-resolution layers. Returns 1 if the URI is safe
 * to concatenate with base_dir, 0 if it must be rejected. */
static int tg3__uri_is_safe(const char *uri, uint32_t uri_len) {
    uint32_t i;
    if (!uri || uri_len == 0) return 0;
    /* No NUL bytes: fopen would truncate; protects against smuggling. */
    for (i = 0; i < uri_len; ++i) {
        if (uri[i] == '\0') return 0;
    }
    /* Reject absolute paths (POSIX and Windows). */
    if (uri[0] == '/' || uri[0] == '\\') return 0;
    /* Reject Windows drive prefixes like "C:". */
    if (uri_len >= 2 && uri[1] == ':' &&
        ((uri[0] >= 'A' && uri[0] <= 'Z') || (uri[0] >= 'a' && uri[0] <= 'z'))) {
        return 0;
    }
    /* Reject any ".." segment, separator-aware on both / and \. */
    for (i = 0; i < uri_len - 1u; ++i) {
        if (uri[i] == '.' && uri[i + 1u] == '.' &&
            (i == 0 || uri[i - 1u] == '/' || uri[i - 1u] == '\\') &&
            (i + 2u == uri_len || uri[i + 2u] == '/' || uri[i + 2u] == '\\')) {
            return 0;
        }
    }
    return 1;
}

/* Verified core: writes base_dir, a separator if it needs one, `uri` and a NUL
 * to ctx->path. Returns the length without the NUL, or 0 if it does not fit. */
static uint32_t tg3__external_path(tg3__parse_ctx *ctx, const char *uri, uint32_t uri_len) {
    const char *base = ctx->base_dir;
    uint32_t base_len = ctx->base_dir_len;
    uint32_t n = 0;
    if (uri_len >= TG3__PATH_CAP) return 0;
    if (base && base_len > 0) {
        if (base_len >= TG3__PATH_CAP - uri_len - 1u) return 0;
        TINYGLTF3_MEMCPY(ctx->path, base, base_len);
        n = base_len;
        if (base[base_len - 1u] != '/' && base[base_len - 1u] != '\\') {
            ctx->path[n] = '/';
            n = n + 1u;
        }
    }
    TINYGLTF3_MEMCPY(&ctx->path[n], uri, uri_len);
    n = n + uri_len;
    ctx->path[n] = '\0';
    return n;
}

/* Verified core: gives the file in ctx->file_data back to the callbacks. */
static void tg3__free_external_file(tg3__parse_ctx *ctx) {
    if (ctx->opts.fs.free_file && ctx->file_data) {
        ctx->opts.fs.free_file(ctx->file_data, ctx->file_size, ctx->opts.fs.user_data);
    }
    ctx->file_data = NULL;
}

/* Verified core: reads the file named by `uri` into ctx->file_data and
 * ctx->file_size. Returns 0 after an error; then there is nothing to free. */
static int tg3__load_external_file(tg3__parse_ctx *ctx, const char *uri, uint32_t uri_len) {
    uint32_t path_len;
    int32_t ok;
    if (!tg3__uri_is_safe(uri, uri_len)) {
        TG3__CTX_ERROR(ctx, TG3_ERR_INVALID_VALUE,
                       "External URI rejected (absolute path, '..' segment, or NUL byte)",
                       NULL);
        return 0;
    }
    path_len = tg3__external_path(ctx, uri, uri_len);
    if (path_len == 0) {
        TG3__CTX_ERROR(ctx, TG3_ERR_FILE_READ, "Path of external file is too long", NULL);
        return 0;
    }
    ctx->file_data = NULL;
    ctx->file_size = 0;
    ok = ctx->opts.fs.read_file(&ctx->file_data, &ctx->file_size, ctx->path, path_len,
                                ctx->opts.fs.user_data);
    if (!ok || (!ctx->file_data && ctx->file_size > 0)) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_FILE_READ,
                        NULL, "Failed to read file: %s", ctx->path);
        return 0;
    }
    if (ctx->opts.max_external_file_size > 0 &&
        ctx->file_size > ctx->opts.max_external_file_size) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_FILE_TOO_LARGE, NULL,
                        "External file %s exceeds max_external_file_size (%llu > %llu)",
                        ctx->path, (unsigned long long)ctx->file_size,
                        (unsigned long long)ctx->opts.max_external_file_size);
        tg3__free_external_file(ctx);
        return 0;
    }
    return 1;
}

/* Buffer 0 of a GLB file without a uri: its data is the BIN chunk. */
static int tg3__parse_buffer_bin(tg3__parse_ctx *ctx, tg3_buffer *buf) {
    uint64_t byte_length = buf->byte_length;
    uint8_t *data;
    if (!ctx->bin_data || ctx->bin_size < byte_length) {
        TG3__CTX_ERROR(ctx, TG3_ERR_BUFFER_SIZE_MISMATCH,
                       "GLB BIN chunk missing or smaller than buffer.byteLength", NULL);
        return 0;
    }
    if (ctx->opts.borrow_input_buffers) {
        buf->data.data = ctx->bin_data;
        buf->data.count = byte_length;
        return 1;
    }
    if (!tg3__u64_fits_size(byte_length)) {
        TG3__CTX_ERROR(ctx, TG3_ERR_OUT_OF_MEMORY,
                       "buffer.byteLength exceeds addressable size", NULL);
        return 0;
    }
    data = (uint8_t *)tg3__arena_alloc(ctx->arena, (size_t)byte_length);
    if (!data && byte_length > 0) {
        TG3__CTX_ERROR(ctx, TG3_ERR_OUT_OF_MEMORY,
                       "OOM for buffer data", NULL);
        return 0;
    }
    if (byte_length > 0) TINYGLTF3_MEMCPY(data, ctx->bin_data, (size_t)byte_length);
    buf->data.data = data;
    buf->data.count = byte_length;
    return 1;
}

/* Buffer with a data URI. Decodes the string of the JSON tree (buf->uri is a
 * copy of it), so the text is never in the arena block being written. */
static int tg3__parse_buffer_data_uri(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_buffer *buf) {
    const tg3json_value *uri_it = tg3__json_get(o, "uri");
    uint8_t *decoded;
    tg3__data_uri_result *parts;
    int parsed;
    ctx->decoded_len = 0;
    decoded = tg3__decode_data_uri(ctx->arena, uri_it->u.string.ptr, buf->uri.len,
                                   &ctx->decoded_len, NULL, 0);
    if (!decoded && buf->byte_length > 0) {
        TG3__CTX_ERROR(ctx, TG3_ERR_DATA_URI_DECODE,
                       "Failed to decode buffer data URI", NULL);
        return 0;
    }
    if (!decoded) {
        /* No bytes are declared, so an empty or malformed payload is fine. A
         * payload that did not fit in the arena is not. */
        parts = (tg3__data_uri_result *)tg3__ctx_alloc(ctx, sizeof(tg3__data_uri_result), NULL);
        if (!parts) return 0;
        parsed = tg3__parse_data_uri(uri_it->u.string.ptr, buf->uri.len, parts);
        if (parsed && parts->data_len > 0) {
            tg3__ctx_out_of_memory(ctx, NULL);
            return 0;
        }
    }
    buf->data.data = decoded;
    buf->data.count = ctx->decoded_len;
    return 1;
}

/* Verified core: value of a hexadecimal digit, 16 for other characters. */
static uint32_t tg3__hex_digit(char c) {
    if (c >= '0' && c <= '9') return (uint32_t)(c - '0');
    if (c >= 'A' && c <= 'F') return (uint32_t)(c - 'A') + 10u;
    if (c >= 'a' && c <= 'f') return (uint32_t)(c - 'a') + 10u;
    return 16u;
}

/* Verified core: replaces every %XX in `uri` by the byte it stands for. A '%'
 * without two hexadecimal digits stays as it is. Writes at most uri_len bytes
 * to `out` and returns how many. */
static uint32_t tg3__percent_decode(char *out, const char *uri, uint32_t uri_len) {
    uint32_t i = 0;
    uint32_t n = 0;
    uint32_t hi;
    uint32_t lo;
    while (i < uri_len) {
        hi = 16u;
        lo = 16u;
        if (uri[i] == '%' && uri_len - i > 2u) {
            hi = tg3__hex_digit(uri[i + 1u]);
            lo = tg3__hex_digit(uri[i + 2u]);
        }
        if (hi < 16u && lo < 16u) {
            out[n] = (char)(hi * 16u + lo);
            i = i + 3u;
        } else {
            out[n] = uri[i];
            i = i + 1u;
        }
        n = n + 1u;
    }
    return n;
}

/* Verified core: buffer in an external file. Only called with
 * opts.fs.read_file. The URI is decoded before it is checked, so that an
 * escaped "..", '/' or NUL byte is rejected like a plain one. */
static int tg3__parse_buffer_file(tg3__parse_ctx *ctx, tg3_buffer *buf) {
    uint8_t *data;
    int ok;
    char *uri;
    uint32_t uri_len;
    uri = (char *)tg3__arena_alloc(ctx->arena, (size_t)buf->uri.len);
    if (!uri) {
        TG3__CTX_ERROR(ctx, TG3_ERR_OUT_OF_MEMORY,
                       "OOM for external buffer data", NULL);
        return 0;
    }
    uri_len = tg3__percent_decode(uri, buf->uri.data, buf->uri.len);
    ok = tg3__load_external_file(ctx, uri, uri_len);
    if (!ok) return 0;
    if (!tg3__u64_fits_size(ctx->file_size)) {
        TG3__CTX_ERROR(ctx, TG3_ERR_OUT_OF_MEMORY,
                       "external buffer exceeds addressable size", NULL);
        tg3__free_external_file(ctx);
        return 0;
    }
    data = (uint8_t *)tg3__arena_alloc(ctx->arena, (size_t)ctx->file_size);
    if (!data && ctx->file_size > 0) {
        TG3__CTX_ERROR(ctx, TG3_ERR_OUT_OF_MEMORY,
                       "OOM for external buffer data", NULL);
        tg3__free_external_file(ctx);
        return 0;
    }
    if (ctx->file_size > 0) TINYGLTF3_MEMCPY(data, ctx->file_data, (size_t)ctx->file_size);
    tg3__free_external_file(ctx);
    buf->data.data = data;
    buf->data.count = ctx->file_size;
    return 1;
}

static int tg3__parse_buffer(tg3__parse_ctx *ctx, const tg3json_value *o,
                             tg3_buffer *buf, int32_t buf_idx) {
    int ok;
    tg3__zero(buf, sizeof(*buf));
    tg3__parse_string(ctx, o, "name", &buf->name, 0, "/buffer");
    tg3__parse_string(ctx, o, "uri", &buf->uri, 0, "/buffer");
    tg3__parse_uint64(ctx, o, "byteLength", &buf->byte_length, 1, "/buffer");
    if (ctx->is_binary && buf_idx == 0 && buf->uri.len == 0) {
        ok = tg3__parse_buffer_bin(ctx, buf);
        if (!ok) return 0;
    } else if (buf->uri.len > 0) {
        if (tg3_is_data_uri(buf->uri.data, buf->uri.len)) {
            ok = tg3__parse_buffer_data_uri(ctx, o, buf);
            if (!ok) return 0;
        } else if (!ctx->opts.fs.read_file) {
            TG3__CTX_ERROR(ctx, TG3_ERR_FS_NOT_AVAILABLE,
                           "No filesystem callbacks available", NULL);
        } else {
            ok = tg3__parse_buffer_file(ctx, buf);
            if (!ok) return 0;
        }
    }
    tg3__parse_extras_and_extensions(ctx, o, &buf->ext);
    return 1;
}

static int tg3__parse_buffer_view(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_buffer_view *bv) {
    int32_t stride;
    tg3__zero(bv, sizeof(*bv));
    bv->buffer = -1;
    tg3__parse_string(ctx, o, "name", &bv->name, 0, "/bufferView");
    tg3__parse_int(ctx, o, "buffer", &bv->buffer, 1, "/bufferView");
    tg3__parse_uint64(ctx, o, "byteOffset", &bv->byte_offset, 0, "/bufferView");
    tg3__parse_uint64(ctx, o, "byteLength", &bv->byte_length, 1, "/bufferView");
    tg3__parse_int(ctx, o, "byteStride", (int32_t *)&bv->byte_stride, 0, "/bufferView");
    stride = (int32_t)bv->byte_stride;
    /* glTF spec: byteStride is 0 (tightly packed) or in [4, 252]. Reject
     * negatives so the (uint32_t) cast cannot wrap to 2^32-1 and propagate
     * into downstream size math; reject 1..3 so consumers that pre-allocate
     * `count * stride` cannot underallocate against a spec-non-conforming
     * stride. */
    if (stride != 0 && (stride < 4 || stride > 252)) {
        TG3__CTX_ERRORF(ctx, TG3_ERR_INVALID_VALUE, "/bufferView",
                        "byteStride %d must be 0 or in [4, 252]", stride);
        bv->byte_stride = 0;
        return 0;
    }
    tg3__parse_int(ctx, o, "target", &bv->target, 0, "/bufferView");
    tg3__parse_extras_and_extensions(ctx, o, &bv->ext);
    return 1;
}

static int tg3__parse_image(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_image *img) {
    tg3__zero(img, sizeof(*img));
    img->width = -1; img->height = -1; img->component = -1; img->bits = -1; img->pixel_type = -1; img->buffer_view = -1;
    tg3__parse_string(ctx, o, "name", &img->name, 0, "/image");
    tg3__parse_string(ctx, o, "uri", &img->uri, 0, "/image");
    tg3__parse_string(ctx, o, "mimeType", &img->mime_type, 0, "/image");
    tg3__parse_int(ctx, o, "bufferView", &img->buffer_view, 0, "/image");
    if (ctx->opts.images_as_is) img->as_is = 1;
    tg3__parse_extras_and_extensions(ctx, o, &img->ext);
    return 1;
}

static int tg3__parse_sampler(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_sampler *samp) {
    tg3__zero(samp, sizeof(*samp));
    samp->min_filter = -1; samp->mag_filter = -1;
    samp->wrap_s = TG3_TEXTURE_WRAP_REPEAT; samp->wrap_t = TG3_TEXTURE_WRAP_REPEAT;
    tg3__parse_string(ctx, o, "name", &samp->name, 0, "/sampler");
    tg3__parse_int(ctx, o, "minFilter", &samp->min_filter, 0, "/sampler");
    tg3__parse_int(ctx, o, "magFilter", &samp->mag_filter, 0, "/sampler");
    tg3__parse_int(ctx, o, "wrapS", &samp->wrap_s, 0, "/sampler");
    tg3__parse_int(ctx, o, "wrapT", &samp->wrap_t, 0, "/sampler");
    tg3__parse_extras_and_extensions(ctx, o, &samp->ext);
    return 1;
}

static int tg3__parse_texture(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_texture *tex) {
    tg3__zero(tex, sizeof(*tex));
    tex->sampler = -1; tex->source = -1;
    tg3__parse_string(ctx, o, "name", &tex->name, 0, "/texture");
    tg3__parse_int(ctx, o, "sampler", &tex->sampler, 0, "/texture");
    tg3__parse_int(ctx, o, "source", &tex->source, 0, "/texture");
    tg3__parse_extras_and_extensions(ctx, o, &tex->ext);
    return 1;
}

static int tg3__parse_material(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_material *mat) {
    const tg3json_value *pbr_it;
    const tg3json_value *ext_it;
    tg3__zero(mat, sizeof(*mat));
    tg3__init_pbr(&mat->pbr_metallic_roughness);
    tg3__init_normal_texture_info(&mat->normal_texture);
    tg3__init_occlusion_texture_info(&mat->occlusion_texture);
    tg3__init_texture_info(&mat->emissive_texture);
    mat->alpha_cutoff = 0.5;
    tg3__parse_string(ctx, o, "name", &mat->name, 0, "/material");
    tg3__parse_number_to_fixed(o, "emissiveFactor", mat->emissive_factor, 3);
    {
        tg3__parse_string(ctx, o, "alphaMode", &mat->alpha_mode, 0, "/material");
        if (mat->alpha_mode.len == 0) tg3__ctx_str(ctx, "OPAQUE", 6, &mat->alpha_mode);
    }
    tg3__parse_double(ctx, o, "alphaCutoff", &mat->alpha_cutoff, 0, "/material");
    tg3__parse_bool(ctx, o, "doubleSided", &mat->double_sided, 0, "/material");
    pbr_it = tg3__json_get(o, "pbrMetallicRoughness");
    if (tg3__json_is_object(pbr_it)) {
        tg3__parse_number_to_fixed(pbr_it, "baseColorFactor", mat->pbr_metallic_roughness.base_color_factor, 4);
        tg3__parse_double(ctx, pbr_it, "metallicFactor", &mat->pbr_metallic_roughness.metallic_factor, 0, "/material/pbrMetallicRoughness");
        tg3__parse_double(ctx, pbr_it, "roughnessFactor", &mat->pbr_metallic_roughness.roughness_factor, 0, "/material/pbrMetallicRoughness");
        tg3__parse_texture_info(ctx, pbr_it, "baseColorTexture", &mat->pbr_metallic_roughness.base_color_texture);
        tg3__parse_texture_info(ctx, pbr_it, "metallicRoughnessTexture", &mat->pbr_metallic_roughness.metallic_roughness_texture);
        tg3__parse_extras_and_extensions(ctx, pbr_it, &mat->pbr_metallic_roughness.ext);
    }
    tg3__parse_normal_texture_info(ctx, o, "normalTexture", &mat->normal_texture);
    tg3__parse_occlusion_texture_info(ctx, o, "occlusionTexture", &mat->occlusion_texture);
    tg3__parse_texture_info(ctx, o, "emissiveTexture", &mat->emissive_texture);
    ext_it = tg3__json_get(o, "extensions");
    if (tg3__json_is_object(ext_it)) {
        const tg3json_value *lod_it = tg3json_object_get(ext_it, "MSFT_lod");
        if (tg3__json_is_object(lod_it)) {
            tg3__parse_int_array(ctx, lod_it, "ids", &mat->lods, &mat->lods_count, 0, "/material/extensions/MSFT_lod");
        }
    }
    tg3__parse_extras_and_extensions(ctx, o, &mat->ext);
    return 1;
}

/* Attribute map of a primitive or of one morph target: NULL if it is empty or
 * could not be allocated (recorded in ctx). */
static tg3_str_int_pair *tg3__parse_attributes(tg3__parse_ctx *ctx, const tg3json_value *o,
                                               int is_target) {
    size_t count = tg3json_object_size(o);
    size_t i;
    tg3_str_int_pair *attrs;
    int ok;
    if (count == 0) return NULL;
    ok = tg3__array_count_ok(ctx, count, sizeof(tg3_str_int_pair), is_target ? "targets" : "attributes");
    if (!ok) return NULL;
    attrs = (tg3_str_int_pair *)tg3__ctx_alloc(ctx, count * sizeof(tg3_str_int_pair),
                                               is_target ? "/primitive/targets" : "/primitive/attributes");
    if (!attrs) return NULL;
    for (i = 0; i < count; ++i) {
        const tg3json_object_entry *entry = tg3json_object_at(o, i);
        tg3__ctx_str(ctx, entry->key, (uint32_t)entry->key_len, &attrs[i].key);
        ok = tg3__json_number_to_int32(entry->value, &attrs[i].value);
        if (!ok) {
            if (is_target) {
                TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH, "/primitive/targets",
                                "Target attribute '%s' must be a finite int32-valued number",
                                entry->key ? entry->key : "");
            } else {
                TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH, "/primitive/attributes",
                                "Attribute '%s' must be a finite int32-valued number",
                                entry->key ? entry->key : "");
            }
            attrs[i].value = 0;
        }
    }
    return attrs;
}

static void tg3__parse_targets(tg3__parse_ctx *ctx, const tg3json_value *targets_it,
                               tg3_primitive *prim) {
    size_t count = tg3json_array_size(targets_it);
    size_t i;
    const tg3_str_int_pair **arrays;
    uint32_t *counts;
    int ok;
    if (count == 0) return;
    ok = tg3__array_count_ok(ctx, count, sizeof(void *), "targets");
    if (!ok) return;
    arrays = (const tg3_str_int_pair **)tg3__ctx_alloc(ctx, count * sizeof(tg3_str_int_pair *), "/primitive/targets");
    if (!arrays) return;
    counts = (uint32_t *)tg3__ctx_alloc(ctx, count * sizeof(uint32_t), "/primitive/targets");
    if (!counts) return;
    for (i = 0; i < count; ++i) {
        const tg3json_value *item = tg3json_array_get(targets_it, i);
        tg3_str_int_pair *attrs = NULL;
        if (tg3__json_is_object(item)) attrs = tg3__parse_attributes(ctx, item, 1);
        arrays[i] = attrs;
        counts[i] = attrs ? (uint32_t)tg3json_object_size(item) : 0u;
    }
    prim->targets = arrays;
    prim->target_attribute_counts = counts;
    prim->targets_count = (uint32_t)count;
}

static int tg3__parse_primitive(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_primitive *prim) {
    const tg3json_value *attr_it;
    const tg3json_value *targets_it;
    tg3__zero(prim, sizeof(*prim));
    prim->material = -1; prim->indices = -1; prim->mode = TG3_MODE_TRIANGLES;
    tg3__parse_int(ctx, o, "material", &prim->material, 0, "/primitive");
    tg3__parse_int(ctx, o, "indices", &prim->indices, 0, "/primitive");
    tg3__parse_int(ctx, o, "mode", &prim->mode, 0, "/primitive");
    attr_it = tg3__json_get(o, "attributes");
    if (tg3__json_is_object(attr_it)) {
        tg3_str_int_pair *attrs;
        attrs = tg3__parse_attributes(ctx, attr_it, 0);
        if (attrs) {
            prim->attributes = attrs;
            prim->attributes_count = (uint32_t)tg3json_object_size(attr_it);
        }
    }
    targets_it = tg3__json_get(o, "targets");
    if (tg3__json_is_array(targets_it)) tg3__parse_targets(ctx, targets_it, prim);
    tg3__parse_extras_and_extensions(ctx, o, &prim->ext);
    return 1;
}

/* Array member `key` of `o` whose elements are all kept, whatever their kind:
 * the element parser reports missing fields. */
#define TG3__DEFINE_PARSE_ITEMS(name, Type, parse_fn) \
    static void name(tg3__parse_ctx *ctx, const tg3json_value *o, const char *key, \
                     const Type **out, uint32_t *out_count, const char *parent) { \
        const tg3json_value *arr = tg3__json_get(o, key); \
        size_t count; \
        size_t i; \
        Type *items; \
        int ok; \
        if (!tg3__json_is_array(arr)) return; \
        count = tg3json_array_size(arr); \
        if (count == 0) return; \
        ok = tg3__array_count_ok(ctx, count, sizeof(Type), key); \
        if (!ok) return; \
        items = (Type *)tg3__ctx_alloc(ctx, count * sizeof(Type), parent); \
        if (!items) return; \
        for (i = 0; i < count; ++i) parse_fn(ctx, tg3json_array_get(arr, i), &items[i]); \
        *out = items; \
        *out_count = (uint32_t)count; \
    }

TG3__DEFINE_PARSE_ITEMS(tg3__parse_primitives, tg3_primitive, tg3__parse_primitive)

static int tg3__parse_mesh(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_mesh *mesh) {
    tg3__zero(mesh, sizeof(*mesh));
    tg3__parse_string(ctx, o, "name", &mesh->name, 0, "/mesh");
    tg3__parse_primitives(ctx, o, "primitives", &mesh->primitives, &mesh->primitives_count, "/mesh/primitives");
    tg3__parse_number_array(ctx, o, "weights", &mesh->weights, &mesh->weights_count, 0, "/mesh");
    tg3__parse_extras_and_extensions(ctx, o, &mesh->ext);
    return 1;
}

static int tg3__parse_node(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_node *node) {
    const tg3json_value *ext_it;
    tg3__init_node(node);
    tg3__parse_string(ctx, o, "name", &node->name, 0, "/node");
    tg3__parse_int(ctx, o, "camera", &node->camera, 0, "/node");
    tg3__parse_int(ctx, o, "skin", &node->skin, 0, "/node");
    tg3__parse_int(ctx, o, "mesh", &node->mesh, 0, "/node");
    tg3__parse_int_array(ctx, o, "children", &node->children, &node->children_count, 0, "/node");
    if (tg3__json_has(o, "matrix")) { tg3__parse_number_to_fixed(o, "matrix", node->matrix, 16); node->has_matrix = 1; }
    if (tg3__json_has(o, "translation")) tg3__parse_number_to_fixed(o, "translation", node->translation, 3);
    if (tg3__json_has(o, "rotation")) tg3__parse_number_to_fixed(o, "rotation", node->rotation, 4);
    if (tg3__json_has(o, "scale")) tg3__parse_number_to_fixed(o, "scale", node->scale, 3);
    tg3__parse_number_array(ctx, o, "weights", &node->weights, &node->weights_count, 0, "/node");
    ext_it = tg3__json_get(o, "extensions");
    if (tg3__json_is_object(ext_it)) {
        const tg3json_value *khr_lights = tg3json_object_get(ext_it, "KHR_lights_punctual");
        const tg3json_value *khr_audio = tg3json_object_get(ext_it, "KHR_audio");
        const tg3json_value *msft_lod = tg3json_object_get(ext_it, "MSFT_lod");
        if (tg3__json_is_object(khr_lights)) tg3__parse_int(ctx, khr_lights, "light", &node->light, 0, "/node/extensions/KHR_lights_punctual");
        if (tg3__json_is_object(khr_audio)) tg3__parse_int(ctx, khr_audio, "emitter", &node->emitter, 0, "/node/extensions/KHR_audio");
        if (tg3__json_is_object(msft_lod)) tg3__parse_int_array(ctx, msft_lod, "ids", &node->lods, &node->lods_count, 0, "/node/extensions/MSFT_lod");
    }
    tg3__parse_extras_and_extensions(ctx, o, &node->ext);
    return 1;
}

static int tg3__parse_skin(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_skin *skin) {
    tg3__zero(skin, sizeof(*skin));
    skin->inverse_bind_matrices = -1; skin->skeleton = -1;
    tg3__parse_string(ctx, o, "name", &skin->name, 0, "/skin");
    tg3__parse_int(ctx, o, "inverseBindMatrices", &skin->inverse_bind_matrices, 0, "/skin");
    tg3__parse_int(ctx, o, "skeleton", &skin->skeleton, 0, "/skin");
    tg3__parse_int_array(ctx, o, "joints", &skin->joints, &skin->joints_count, 1, "/skin");
    tg3__parse_extras_and_extensions(ctx, o, &skin->ext);
    return 1;
}

static int tg3__parse_animation_channel(tg3__parse_ctx *ctx, const tg3json_value *o,
                                        tg3_animation_channel *ch) {
    const tg3json_value *tgt_it;
    tg3__zero(ch, sizeof(*ch));
    ch->sampler = -1;
    ch->target.node = -1;
    tg3__parse_int(ctx, o, "sampler", &ch->sampler, 1, "/animation/channel");
    tgt_it = tg3__json_get(o, "target");
    if (tg3__json_is_object(tgt_it)) {
        tg3__parse_int(ctx, tgt_it, "node", &ch->target.node, 0, "/animation/channel/target");
        tg3__parse_string(ctx, tgt_it, "path", &ch->target.path, 1, "/animation/channel/target");
        tg3__parse_extras_and_extensions(ctx, tgt_it, &ch->target.ext);
    }
    tg3__parse_extras_and_extensions(ctx, o, &ch->ext);
    return 1;
}

static int tg3__parse_animation_sampler(tg3__parse_ctx *ctx, const tg3json_value *o,
                                        tg3_animation_sampler *samp) {
    tg3__zero(samp, sizeof(*samp));
    samp->input = -1; samp->output = -1;
    tg3__parse_int(ctx, o, "input", &samp->input, 1, "/animation/sampler");
    tg3__parse_int(ctx, o, "output", &samp->output, 1, "/animation/sampler");
    tg3__parse_string(ctx, o, "interpolation", &samp->interpolation, 0, "/animation/sampler");
    if (samp->interpolation.len == 0) tg3__ctx_str(ctx, "LINEAR", 6, &samp->interpolation);
    tg3__parse_extras_and_extensions(ctx, o, &samp->ext);
    return 1;
}

TG3__DEFINE_PARSE_ITEMS(tg3__parse_animation_channels, tg3_animation_channel, tg3__parse_animation_channel)
TG3__DEFINE_PARSE_ITEMS(tg3__parse_animation_samplers, tg3_animation_sampler, tg3__parse_animation_sampler)

static int tg3__parse_animation(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_animation *anim) {
    tg3__zero(anim, sizeof(*anim));
    tg3__parse_string(ctx, o, "name", &anim->name, 0, "/animation");
    tg3__parse_animation_channels(ctx, o, "channels", &anim->channels, &anim->channels_count, "/animation/channels");
    tg3__parse_animation_samplers(ctx, o, "samplers", &anim->samplers, &anim->samplers_count, "/animation/samplers");
    tg3__parse_extras_and_extensions(ctx, o, &anim->ext);
    return 1;
}

static int tg3__parse_camera(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_camera *cam) {
    const tg3json_value *it;
    tg3__zero(cam, sizeof(*cam));
    tg3__parse_string(ctx, o, "name", &cam->name, 0, "/camera");
    tg3__parse_string(ctx, o, "type", &cam->type, 1, "/camera");
    if (cam->type.data && tg3__str_eq_cstr(&cam->type, "perspective")) {
        it = tg3__json_get(o, "perspective");
        if (tg3__json_is_object(it)) {
            tg3__parse_double(ctx, it, "aspectRatio", &cam->perspective.aspect_ratio, 0, "/camera/perspective");
            tg3__parse_double(ctx, it, "yfov", &cam->perspective.yfov, 1, "/camera/perspective");
            tg3__parse_double(ctx, it, "zfar", &cam->perspective.zfar, 0, "/camera/perspective");
            tg3__parse_double(ctx, it, "znear", &cam->perspective.znear, 1, "/camera/perspective");
            tg3__parse_extras_and_extensions(ctx, it, &cam->perspective.ext);
        }
    } else if (cam->type.data && tg3__str_eq_cstr(&cam->type, "orthographic")) {
        it = tg3__json_get(o, "orthographic");
        if (tg3__json_is_object(it)) {
            tg3__parse_double(ctx, it, "xmag", &cam->orthographic.xmag, 1, "/camera/orthographic");
            tg3__parse_double(ctx, it, "ymag", &cam->orthographic.ymag, 1, "/camera/orthographic");
            tg3__parse_double(ctx, it, "zfar", &cam->orthographic.zfar, 1, "/camera/orthographic");
            tg3__parse_double(ctx, it, "znear", &cam->orthographic.znear, 1, "/camera/orthographic");
            tg3__parse_extras_and_extensions(ctx, it, &cam->orthographic.ext);
        }
    }
    tg3__parse_extras_and_extensions(ctx, o, &cam->ext);
    return 1;
}

static int tg3__parse_scene(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_scene *scene) {
    const tg3json_value *ext_it;
    tg3__zero(scene, sizeof(*scene));
    tg3__parse_string(ctx, o, "name", &scene->name, 0, "/scene");
    tg3__parse_int_array(ctx, o, "nodes", &scene->nodes, &scene->nodes_count, 0, "/scene");
    ext_it = tg3__json_get(o, "extensions");
    if (tg3__json_is_object(ext_it)) {
        const tg3json_value *audio_it = tg3json_object_get(ext_it, "KHR_audio");
        if (tg3__json_is_object(audio_it)) {
            tg3__parse_int_array(ctx, audio_it, "emitters", &scene->audio_emitters, &scene->audio_emitters_count, 0, "/scene/extensions/KHR_audio");
        }
    }
    tg3__parse_extras_and_extensions(ctx, o, &scene->ext);
    return 1;
}

static int tg3__parse_light(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_light *light) {
    const tg3json_value *spot_it;
    tg3__zero(light, sizeof(*light));
    light->color[0] = 1.0; light->color[1] = 1.0; light->color[2] = 1.0;
    light->intensity = 1.0; light->spot.outer_cone_angle = 0.7853981634;
    tg3__parse_string(ctx, o, "name", &light->name, 0, "/light");
    tg3__parse_string(ctx, o, "type", &light->type, 1, "/light");
    tg3__parse_double(ctx, o, "intensity", &light->intensity, 0, "/light");
    tg3__parse_double(ctx, o, "range", &light->range, 0, "/light");
    tg3__parse_number_to_fixed(o, "color", light->color, 3);
    spot_it = tg3__json_get(o, "spot");
    if (tg3__json_is_object(spot_it)) {
        tg3__parse_double(ctx, spot_it, "innerConeAngle", &light->spot.inner_cone_angle, 0, "/light/spot");
        tg3__parse_double(ctx, spot_it, "outerConeAngle", &light->spot.outer_cone_angle, 0, "/light/spot");
        tg3__parse_extras_and_extensions(ctx, spot_it, &light->spot.ext);
    }
    tg3__parse_extras_and_extensions(ctx, o, &light->ext);
    return 1;
}

static int tg3__parse_audio_source(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_audio_source *src) {
    tg3__zero(src, sizeof(*src));
    src->buffer_view = -1;
    tg3__parse_string(ctx, o, "name", &src->name, 0, "/audioSource");
    tg3__parse_string(ctx, o, "uri", &src->uri, 0, "/audioSource");
    tg3__parse_int(ctx, o, "bufferView", &src->buffer_view, 0, "/audioSource");
    tg3__parse_string(ctx, o, "mimeType", &src->mime_type, 0, "/audioSource");
    tg3__parse_extras_and_extensions(ctx, o, &src->ext);
    return 1;
}

static int tg3__parse_file(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_file *f) {
    tg3__zero(f, sizeof(*f));
    tg3__parse_string(ctx, o, "uri", &f->uri, 0, "/files");
    tg3__parse_string(ctx, o, "mimeType", &f->mime_type, 0, "/files");
    tg3__parse_extras_and_extensions(ctx, o, &f->ext);
    return 1;
}

static int tg3__parse_audio_emitter(tg3__parse_ctx *ctx, const tg3json_value *o, tg3_audio_emitter *emitter) {
    const tg3json_value *pos_it;
    tg3__zero(emitter, sizeof(*emitter));
    emitter->gain = 1.0; emitter->source = -1;
    emitter->positional.cone_inner_angle = 6.283185307179586;
    emitter->positional.cone_outer_angle = 6.283185307179586;
    emitter->positional.max_distance = 100.0; emitter->positional.ref_distance = 1.0; emitter->positional.rolloff_factor = 1.0;
    tg3__parse_string(ctx, o, "name", &emitter->name, 0, "/audioEmitter");
    tg3__parse_double(ctx, o, "gain", &emitter->gain, 0, "/audioEmitter");
    tg3__parse_bool(ctx, o, "loop", &emitter->loop, 0, "/audioEmitter");
    tg3__parse_bool(ctx, o, "playing", &emitter->playing, 0, "/audioEmitter");
    tg3__parse_string(ctx, o, "type", &emitter->type, 0, "/audioEmitter");
    tg3__parse_string(ctx, o, "distanceModel", &emitter->distance_model, 0, "/audioEmitter");
    tg3__parse_int(ctx, o, "source", &emitter->source, 0, "/audioEmitter");
    pos_it = tg3__json_get(o, "positional");
    if (tg3__json_is_object(pos_it)) {
        tg3__parse_double(ctx, pos_it, "coneInnerAngle", &emitter->positional.cone_inner_angle, 0, "/positional");
        tg3__parse_double(ctx, pos_it, "coneOuterAngle", &emitter->positional.cone_outer_angle, 0, "/positional");
        tg3__parse_double(ctx, pos_it, "coneOuterGain", &emitter->positional.cone_outer_gain, 0, "/positional");
        tg3__parse_double(ctx, pos_it, "maxDistance", &emitter->positional.max_distance, 0, "/positional");
        tg3__parse_double(ctx, pos_it, "refDistance", &emitter->positional.ref_distance, 0, "/positional");
        tg3__parse_double(ctx, pos_it, "rolloffFactor", &emitter->positional.rolloff_factor, 0, "/positional");
        tg3__parse_extras_and_extensions(ctx, pos_it, &emitter->positional.ext);
    }
    tg3__parse_extras_and_extensions(ctx, o, &emitter->ext);
    return 1;
}

/* Top-level array member `key` of `o`: an element that is not an object is an
 * error and is left out, so every element of the model is safe to read. */
#define TG3__DEFINE_PARSE_SECTION(name, Type, PARSE_ITEM) \
    static tg3_error_code name(tg3__parse_ctx *ctx, const tg3json_value *o, const char *key, \
                               const Type **out, uint32_t *out_count) { \
        const tg3json_value *arr = tg3__json_get(o, key); \
        size_t count; \
        size_t i; \
        size_t n = 0; \
        Type *items; \
        int ok; \
        if (!tg3__json_is_array(arr)) return TG3_OK; \
        count = tg3json_array_size(arr); \
        if (count == 0) return TG3_OK; \
        ok = tg3__array_count_ok(ctx, count, sizeof(Type), key); \
        if (!ok) return TG3_OK; \
        items = (Type *)tg3__ctx_alloc(ctx, count * sizeof(Type), key); \
        if (!items) return TG3_ERR_OUT_OF_MEMORY; \
        for (i = 0; i < count; ++i) { \
            const tg3json_value *it = tg3json_array_get(arr, i); \
            if (!tg3__json_is_object(it)) { \
                TG3__CTX_ERRORF(ctx, TG3_ERR_JSON_TYPE_MISMATCH, key, "Element %u must be an object", (unsigned)i); \
                continue; \
            } \
            PARSE_ITEM; \
            ++n; \
        } \
        *out = items; \
        *out_count = (uint32_t)n; \
        /* never hand incomplete elements to stream callbacks */ \
        return ctx->out_of_memory ? TG3_ERR_OUT_OF_MEMORY : TG3_OK; \
    }

TG3__DEFINE_PARSE_SECTION(tg3__parse_files, tg3_file, tg3__parse_file(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_buffers, tg3_buffer, tg3__parse_buffer(ctx, it, &items[n], (int32_t)i))
TG3__DEFINE_PARSE_SECTION(tg3__parse_buffer_views, tg3_buffer_view, tg3__parse_buffer_view(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_accessors, tg3_accessor, tg3__parse_accessor(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_meshes, tg3_mesh, tg3__parse_mesh(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_nodes, tg3_node, tg3__parse_node(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_materials, tg3_material, tg3__parse_material(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_textures, tg3_texture, tg3__parse_texture(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_samplers, tg3_sampler, tg3__parse_sampler(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_images, tg3_image, tg3__parse_image(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_skins, tg3_skin, tg3__parse_skin(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_animations, tg3_animation, tg3__parse_animation(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_cameras, tg3_camera, tg3__parse_camera(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_scenes, tg3_scene, tg3__parse_scene(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_lights, tg3_light, tg3__parse_light(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_audio_sources, tg3_audio_source, tg3__parse_audio_source(ctx, it, &items[n]))
TG3__DEFINE_PARSE_SECTION(tg3__parse_audio_emitters, tg3_audio_emitter, tg3__parse_audio_emitter(ctx, it, &items[n]))

/* ---- Verified core: stream callbacks ----
 * Each function hands the elements of a finished section to the callback, in
 * order. The model below each element is complete, and no reference to it is
 * kept. Only called with opts.stream. */
static tg3_error_code tg3__stream_asset(const tg3_stream_callbacks *cbs, const tg3_asset *asset) {
    tg3_stream_action action;
    if (!cbs->on_asset) return TG3_OK;
    action = cbs->on_asset(asset, cbs->user_data);
    if (action == TG3_STREAM_ABORT) return TG3_ERR_STREAM_ABORTED;
    return TG3_OK;
}

#define TG3__STREAM_FN(fn_name, type, cb_name) \
    static tg3_error_code fn_name(const tg3_stream_callbacks *cbs, const type *items, uint32_t count) { \
        tg3_stream_action action; \
        uint32_t i; \
        if (!cbs->cb_name) return TG3_OK; \
        for (i = 0; i < count; ++i) { \
            action = cbs->cb_name(&items[i], (int32_t)i, cbs->user_data); \
            if (action == TG3_STREAM_ABORT) return TG3_ERR_STREAM_ABORTED; \
        } \
        return TG3_OK; \
    }

TG3__STREAM_FN(tg3__stream_buffers, tg3_buffer, on_buffer)
TG3__STREAM_FN(tg3__stream_buffer_views, tg3_buffer_view, on_buffer_view)
TG3__STREAM_FN(tg3__stream_accessors, tg3_accessor, on_accessor)
TG3__STREAM_FN(tg3__stream_meshes, tg3_mesh, on_mesh)
TG3__STREAM_FN(tg3__stream_nodes, tg3_node, on_node)
TG3__STREAM_FN(tg3__stream_materials, tg3_material, on_material)
TG3__STREAM_FN(tg3__stream_textures, tg3_texture, on_texture)
TG3__STREAM_FN(tg3__stream_samplers, tg3_sampler, on_sampler)
TG3__STREAM_FN(tg3__stream_images, tg3_image, on_image)
TG3__STREAM_FN(tg3__stream_skins, tg3_skin, on_skin)
TG3__STREAM_FN(tg3__stream_animations, tg3_animation, on_animation)
TG3__STREAM_FN(tg3__stream_cameras, tg3_camera, on_camera)
TG3__STREAM_FN(tg3__stream_scenes, tg3_scene, on_scene)
TG3__STREAM_FN(tg3__stream_lights, tg3_light, on_light)

#undef TG3__STREAM_FN

/* ---- Verified core: index and range predicates ----------------------------
 * tg3__indices_ok / tg3__ranges_ok are pure (no allocation, no error pushes,
 * no globals) and are the functions the Lean specification refines:
 *   tg3__indices_ok  <->  GlTF.Validate.indicesOk
 *   tg3__ranges_ok   <->  GlTF.Validate.rangesOk
 * The reporting wrappers below take their verdict from these predicates, so a
 * bug in the message-producing loops can never change whether a model is
 * accepted. */

static int32_t tg3__idx_ok(int32_t idx, uint32_t count) {
    return idx >= 0 && (uint32_t)idx < count;
}

static int32_t tg3__opt_idx_ok(int32_t idx, uint32_t count) {
    return idx == -1 || (idx >= 0 && (uint32_t)idx < count);
}

/* 1 when every int32_t index field of `m` addresses an existing object. */
static int32_t tg3__indices_ok(const tg3_model *m) {
    uint32_t i, j;
    uint32_t n_acc = m->accessors_count;
    uint32_t n_bv = m->buffer_views_count;
    uint32_t n_nodes = m->nodes_count;
    uint32_t n_tex = m->textures_count;

    if (m->default_scene != -1 && !tg3__opt_idx_ok(m->default_scene, m->scenes_count)) return 0;
    for (i = 0; i < m->buffer_views_count; ++i) {
        if (!tg3__idx_ok(m->buffer_views[i].buffer, m->buffers_count)) return 0;
    }
    for (i = 0; i < m->accessors_count; ++i) {
        const tg3_accessor *a = &m->accessors[i];
        if (!tg3__opt_idx_ok(a->buffer_view, n_bv)) return 0;
        if (a->sparse.is_sparse) {
            if (!tg3__idx_ok(a->sparse.indices.buffer_view, n_bv)) return 0;
            if (!tg3__idx_ok(a->sparse.values.buffer_view, n_bv)) return 0;
        }
    }
    for (i = 0; i < m->meshes_count; ++i) {
        const tg3_mesh *me = &m->meshes[i];
        for (j = 0; j < me->primitives_count; ++j) {
            const tg3_primitive *p = &me->primitives[j];
            uint32_t ai;
            uint32_t ti;
            if (!tg3__opt_idx_ok(p->indices, n_acc)) return 0;
            if (!tg3__opt_idx_ok(p->material, m->materials_count)) return 0;
            for (ai = 0; ai < p->attributes_count; ++ai) {
                if (!tg3__idx_ok(p->attributes[ai].value, n_acc)) return 0;
            }
            for (ti = 0; ti < p->targets_count; ++ti) {
                uint32_t tcount;
                uint32_t tk;
                if (!p->targets) continue;
                if (!p->targets[ti]) continue;
                tcount = p->target_attribute_counts ? p->target_attribute_counts[ti] : 0;
                for (tk = 0; tk < tcount; ++tk) {
                    if (!tg3__idx_ok(p->targets[ti][tk].value, n_acc)) return 0;
                }
            }
        }
    }
    for (i = 0; i < m->nodes_count; ++i) {
        const tg3_node *n = &m->nodes[i];
        uint32_t k;
        if (!tg3__opt_idx_ok(n->mesh, m->meshes_count)) return 0;
        if (!tg3__opt_idx_ok(n->skin, m->skins_count)) return 0;
        if (!tg3__opt_idx_ok(n->camera, m->cameras_count)) return 0;
        if (!tg3__opt_idx_ok(n->light, m->lights_count)) return 0;
        if (!tg3__opt_idx_ok(n->emitter, m->audio_emitters_count)) return 0;
        for (k = 0; k < n->children_count; ++k) {
            if (!tg3__idx_ok(n->children[k], n_nodes)) return 0;
        }
        for (k = 0; k < n->lods_count; ++k) {
            if (!tg3__idx_ok(n->lods[k], n_nodes)) return 0;
        }
    }
    for (i = 0; i < m->textures_count; ++i) {
        if (!tg3__opt_idx_ok(m->textures[i].source, m->images_count)) return 0;
        if (!tg3__opt_idx_ok(m->textures[i].sampler, m->samplers_count)) return 0;
    }
    for (i = 0; i < m->images_count; ++i) {
        if (!tg3__opt_idx_ok(m->images[i].buffer_view, n_bv)) return 0;
    }
    for (i = 0; i < m->skins_count; ++i) {
        const tg3_skin *s = &m->skins[i];
        uint32_t k;
        if (!tg3__opt_idx_ok(s->inverse_bind_matrices, n_acc)) return 0;
        if (!tg3__opt_idx_ok(s->skeleton, n_nodes)) return 0;
        for (k = 0; k < s->joints_count; ++k) {
            if (!tg3__idx_ok(s->joints[k], n_nodes)) return 0;
        }
    }
    for (i = 0; i < m->animations_count; ++i) {
        const tg3_animation *an = &m->animations[i];
        uint32_t k;
        for (k = 0; k < an->channels_count; ++k) {
            if (!tg3__idx_ok(an->channels[k].sampler, an->samplers_count)) return 0;
            if (!tg3__opt_idx_ok(an->channels[k].target.node, n_nodes)) return 0;
        }
        for (k = 0; k < an->samplers_count; ++k) {
            if (!tg3__idx_ok(an->samplers[k].input, n_acc)) return 0;
            if (!tg3__idx_ok(an->samplers[k].output, n_acc)) return 0;
        }
    }
    for (i = 0; i < m->scenes_count; ++i) {
        const tg3_scene *s = &m->scenes[i];
        uint32_t k;
        for (k = 0; k < s->nodes_count; ++k) {
            if (!tg3__idx_ok(s->nodes[k], n_nodes)) return 0;
        }
        for (k = 0; k < s->audio_emitters_count; ++k) {
            if (!tg3__idx_ok(s->audio_emitters[k], m->audio_emitters_count)) return 0;
        }
    }
    for (i = 0; i < m->materials_count; ++i) {
        const tg3_material *mat = &m->materials[i];
        uint32_t k;
        if (!tg3__opt_idx_ok(mat->pbr_metallic_roughness.base_color_texture.index, n_tex)) return 0;
        if (!tg3__opt_idx_ok(mat->pbr_metallic_roughness.metallic_roughness_texture.index, n_tex)) return 0;
        if (!tg3__opt_idx_ok(mat->normal_texture.index, n_tex)) return 0;
        if (!tg3__opt_idx_ok(mat->occlusion_texture.index, n_tex)) return 0;
        if (!tg3__opt_idx_ok(mat->emissive_texture.index, n_tex)) return 0;
        for (k = 0; k < mat->lods_count; ++k) {
            if (!tg3__idx_ok(mat->lods[k], m->materials_count)) return 0;
        }
    }
    for (i = 0; i < m->audio_sources_count; ++i) {
        if (!tg3__opt_idx_ok(m->audio_sources[i].buffer_view, n_bv)) return 0;
    }
    for (i = 0; i < m->audio_emitters_count; ++i) {
        if (!tg3__opt_idx_ok(m->audio_emitters[i].source, m->audio_sources_count)) return 0;
    }
    for (i = 0; i < m->thumbnails_count; ++i) {
        if (!tg3__idx_ok(m->thumbnails[i], m->images_count)) return 0;
    }
    return 1;
}

/* 1 when [off, off+len) fits in `cap` without wrapping. */
static int32_t tg3__range_fits(uint64_t off, uint64_t len, uint64_t cap) {
    if (off > UINT64_MAX - len) return 0;
    return off + len <= cap;
}

static int32_t tg3__ct_ok_for_accessor(int32_t ct) {
    return ct == TG3_COMPONENT_TYPE_BYTE || ct == TG3_COMPONENT_TYPE_UNSIGNED_BYTE ||
           ct == TG3_COMPONENT_TYPE_SHORT || ct == TG3_COMPONENT_TYPE_UNSIGNED_SHORT ||
           ct == TG3_COMPONENT_TYPE_UNSIGNED_INT || ct == TG3_COMPONENT_TYPE_FLOAT;
}

static int32_t tg3__ct_ok_for_sparse_index(int32_t ct) {
    return ct == TG3_COMPONENT_TYPE_UNSIGNED_BYTE ||
           ct == TG3_COMPONENT_TYPE_UNSIGNED_SHORT ||
           ct == TG3_COMPONENT_TYPE_UNSIGNED_INT;
}

/* 1 when every buffer / bufferView / accessor byte range is inside its
 * container.  Includes valid accessor component types. */
static int32_t tg3__buffer_ok(const tg3_buffer *b) {
    if (b->data.count > 0 && b->byte_length > b->data.count) return 0;
    return 1;
}

static int32_t tg3__buffer_view_ok(const tg3_model *m, const tg3_buffer_view *bv) {
    const tg3_buffer *b;
    uint64_t cap;
    if (bv->buffer < 0 || (uint32_t)bv->buffer >= m->buffers_count) return 1;
    b = &m->buffers[bv->buffer];
    cap = b->byte_length ? b->byte_length : b->data.count;
    return tg3__range_fits(bv->byte_offset, bv->byte_length, cap);
}

static int32_t tg3__accessor_span_ok(uint64_t count, uint64_t byte_offset,
                                     uint64_t elem, uint64_t stride, uint64_t bv_len) {
    uint64_t last = 0;
    uint64_t span = 0;
    if (stride < elem) return 0;
    if (count > 0) {
        uint64_t k = count - 1u;
        if (k != 0 && stride > UINT64_MAX / k) return 0;
        last = k * stride;
        if (last > UINT64_MAX - elem) return 0;
        span = last + elem;
    }
    return tg3__range_fits(byte_offset, span, bv_len);
}

static int32_t tg3__accessor_bv_ok(const tg3_model *m, const tg3_accessor *a,
                                   int32_t cs, int32_t nc) {
    uint64_t elem;
    if (a->buffer_view >= 0 && (uint32_t)a->buffer_view < m->buffer_views_count) {
        const tg3_buffer_view *bv = &m->buffer_views[a->buffer_view];
        uint64_t stride;
        elem = (uint64_t)cs * (uint64_t)nc;
        stride = bv->byte_stride ? (uint64_t)bv->byte_stride : elem;
        if (!tg3__accessor_span_ok(a->count, a->byte_offset, elem, stride, bv->byte_length)) return 0;
    }
    return 1;
}

static int32_t tg3__sparse_count_ok(int32_t sparse_count, uint64_t count) {
    if (sparse_count < 0 || (uint64_t)sparse_count > count) return 0;
    return 1;
}

static int32_t tg3__sparse_indices_ok(uint64_t n, int32_t isz, uint64_t byte_offset,
                                      uint64_t bv_len) {
    uint64_t bytes = 0;
    if (isz <= 0) return 0;
    if (n != 0 && (uint64_t)isz > UINT64_MAX / n) return 0;
    bytes = n * (uint64_t)isz;
    return tg3__range_fits(byte_offset, bytes, bv_len);
}

static int32_t tg3__sparse_values_ok(uint64_t n, uint64_t elem, uint64_t byte_offset,
                                     uint64_t bv_len) {
    uint64_t bytes = 0;
    if (n != 0 && elem > UINT64_MAX / n) return 0;
    bytes = n * elem;
    return tg3__range_fits(byte_offset, bytes, bv_len);
}

static int32_t tg3__accessor_sparse_ok(const tg3_model *m, const tg3_accessor *a,
                                       uint64_t elem) {
    if (a->sparse.is_sparse) {
        uint64_t n;
        if (!tg3__sparse_count_ok(a->sparse.count, a->count)) return 0;
        n = (uint64_t)a->sparse.count;
        if (!tg3__ct_ok_for_sparse_index(a->sparse.indices.component_type)) return 0;
        if (a->sparse.indices.buffer_view >= 0 &&
            (uint32_t)a->sparse.indices.buffer_view < m->buffer_views_count) {
            const tg3_buffer_view *bv = &m->buffer_views[a->sparse.indices.buffer_view];
            int32_t isz = tg3_component_size(a->sparse.indices.component_type);
            if (!tg3__sparse_indices_ok(n, isz, a->sparse.indices.byte_offset, bv->byte_length)) return 0;
        }
        if (a->sparse.values.buffer_view >= 0 &&
            (uint32_t)a->sparse.values.buffer_view < m->buffer_views_count) {
            const tg3_buffer_view *bv = &m->buffer_views[a->sparse.values.buffer_view];
            if (!tg3__sparse_values_ok(n, elem, a->sparse.values.byte_offset, bv->byte_length)) return 0;
        }
    }
    return 1;
}

static int32_t tg3__accessor_ok(const tg3_model *m, const tg3_accessor *a) {
    int32_t cs;
    int32_t nc;
    uint64_t elem;
    if (!tg3__ct_ok_for_accessor(a->component_type)) return 0;
    cs = tg3_component_size(a->component_type);
    nc = tg3_num_components(a->type);
    if (cs <= 0 || nc <= 0) return 0;
    elem = (uint64_t)cs * (uint64_t)nc;
    if (!tg3__accessor_bv_ok(m, a, cs, nc)) return 0;
    if (!tg3__accessor_sparse_ok(m, a, elem)) return 0;
    return 1;
}

static int32_t tg3__ranges_ok(const tg3_model *m) {
    uint32_t i;

    for (i = 0; i < m->buffers_count; ++i) {
        if (!tg3__buffer_ok(&m->buffers[i])) return 0;
    }
    for (i = 0; i < m->buffer_views_count; ++i) {
        if (!tg3__buffer_view_ok(m, &m->buffer_views[i])) return 0;
    }
    for (i = 0; i < m->accessors_count; ++i) {
        if (!tg3__accessor_ok(m, &m->accessors[i])) return 0;
    }
    return 1;
}

/* Post-parse index validation. Walks every int32_t index field populated from
 * JSON and reports out-of-range values so naive consumers cannot dereference
 * attacker-controlled indices into model arrays. Caps reported errors so a
 * pathological input does not flood the error stack. The verdict comes from
 * tg3__indices_ok; returns 1 on success.
 *
 * Every check is one call to a tg3__idx_repN helper whose `ok` argument is
 * the verified tg3__idx_ok / tg3__opt_idx_ok, so the pass stays in the
 * MiniC-translatable subset (formal/GlTF/C/Proofs/T2IndicesReport.lean).
 * The counter saturates at the cap (only `errs < cap` and `errs == 0` are
 * observed). */
#define TG3__IDX_ERR_CAP 64

static int32_t tg3__idx_rep0(tg3__parse_ctx *ctx, int32_t errs, int32_t ok,
                             const char *path, const char *fmt,
                             int32_t idx, uint32_t n) {
    if (ok) return errs;
    if (errs < TG3__IDX_ERR_CAP) {
        tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                         TG3_ERR_INVALID_INDEX, path, fmt, idx, n);
        return errs + 1;
    }
    return errs;
}

static int32_t tg3__idx_rep1(tg3__parse_ctx *ctx, int32_t errs, int32_t ok,
                             const char *path, const char *fmt,
                             uint32_t a, int32_t idx, uint32_t n) {
    if (ok) return errs;
    if (errs < TG3__IDX_ERR_CAP) {
        tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                         TG3_ERR_INVALID_INDEX, path, fmt, a, idx, n);
        return errs + 1;
    }
    return errs;
}

static int32_t tg3__idx_rep2(tg3__parse_ctx *ctx, int32_t errs, int32_t ok,
                             const char *path, const char *fmt,
                             uint32_t a, uint32_t b, int32_t idx, uint32_t n) {
    if (ok) return errs;
    if (errs < TG3__IDX_ERR_CAP) {
        tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                         TG3_ERR_INVALID_INDEX, path, fmt, a, b, idx, n);
        return errs + 1;
    }
    return errs;
}

static int32_t tg3__idx_rep3(tg3__parse_ctx *ctx, int32_t errs, int32_t ok,
                             const char *path, const char *fmt,
                             uint32_t a, uint32_t b, uint32_t c, int32_t idx, uint32_t n) {
    if (ok) return errs;
    if (errs < TG3__IDX_ERR_CAP) {
        tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                         TG3_ERR_INVALID_INDEX, path, fmt, a, b, c, idx, n);
        return errs + 1;
    }
    return errs;
}

static int32_t tg3__idx_rep4(tg3__parse_ctx *ctx, int32_t errs, int32_t ok,
                             const char *path, const char *fmt,
                             uint32_t a, uint32_t b, uint32_t c, uint32_t d,
                             int32_t idx, uint32_t n) {
    if (ok) return errs;
    if (errs < TG3__IDX_ERR_CAP) {
        tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                         TG3_ERR_INVALID_INDEX, path, fmt, a, b, c, d, idx, n);
        return errs + 1;
    }
    return errs;
}

static int32_t tg3__validate_indices(tg3__parse_ctx *ctx, const tg3_model *m) {
    uint32_t i, j;
    int32_t errs = 0;

    if (m->default_scene != -1) {
        errs = tg3__idx_rep0(ctx, errs, tg3__opt_idx_ok(m->default_scene, m->scenes_count),
                             "/scene", "default scene %d out of range [0,%u)",
                             m->default_scene, m->scenes_count);
    }
    for (i = 0; i < m->buffer_views_count && errs < TG3__IDX_ERR_CAP; ++i) {
        errs = tg3__idx_rep1(ctx, errs, tg3__idx_ok(m->buffer_views[i].buffer, m->buffers_count),
                             "/bufferViews", "bufferViews[%u].buffer %d out of range [0,%u)",
                             i, m->buffer_views[i].buffer, m->buffers_count);
    }
    for (i = 0; i < m->accessors_count && errs < TG3__IDX_ERR_CAP; ++i) {
        const tg3_accessor *a = &m->accessors[i];
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(a->buffer_view, m->buffer_views_count),
                             "/accessors", "accessors[%u].bufferView %d out of range [0,%u)",
                             i, a->buffer_view, m->buffer_views_count);
        if (a->sparse.is_sparse) {
            errs = tg3__idx_rep1(ctx, errs, tg3__idx_ok(a->sparse.indices.buffer_view, m->buffer_views_count),
                                 "/accessors", "accessors[%u].sparse.indices.bufferView %d out of range [0,%u)",
                                 i, a->sparse.indices.buffer_view, m->buffer_views_count);
            errs = tg3__idx_rep1(ctx, errs, tg3__idx_ok(a->sparse.values.buffer_view, m->buffer_views_count),
                                 "/accessors", "accessors[%u].sparse.values.bufferView %d out of range [0,%u)",
                                 i, a->sparse.values.buffer_view, m->buffer_views_count);
        }
    }
    for (i = 0; i < m->meshes_count && errs < TG3__IDX_ERR_CAP; ++i) {
        const tg3_mesh *me = &m->meshes[i];
        for (j = 0; j < me->primitives_count && errs < TG3__IDX_ERR_CAP; ++j) {
            const tg3_primitive *p = &me->primitives[j];
            uint32_t ai;
            uint32_t ti;
            errs = tg3__idx_rep2(ctx, errs, tg3__opt_idx_ok(p->indices, m->accessors_count),
                                 "/meshes", "meshes[%u].primitives[%u].indices %d out of range [0,%u)",
                                 i, j, p->indices, m->accessors_count);
            errs = tg3__idx_rep2(ctx, errs, tg3__opt_idx_ok(p->material, m->materials_count),
                                 "/meshes", "meshes[%u].primitives[%u].material %d out of range [0,%u)",
                                 i, j, p->material, m->materials_count);
            for (ai = 0; ai < p->attributes_count && errs < TG3__IDX_ERR_CAP; ++ai) {
                errs = tg3__idx_rep3(ctx, errs, tg3__idx_ok(p->attributes[ai].value, m->accessors_count),
                                     "/meshes", "meshes[%u].primitives[%u].attributes[%u] %d out of range [0,%u)",
                                     i, j, ai, p->attributes[ai].value, m->accessors_count);
            }
            for (ti = 0; ti < p->targets_count && errs < TG3__IDX_ERR_CAP; ++ti) {
                uint32_t tk;
                uint32_t tcount;
                const tg3_str_int_pair *tarr;
                if (!p->targets) continue;
                tarr = p->targets[ti];
                if (!tarr) continue;
                tcount = p->target_attribute_counts ? p->target_attribute_counts[ti] : 0;
                for (tk = 0; tk < tcount && errs < TG3__IDX_ERR_CAP; ++tk) {
                    errs = tg3__idx_rep4(ctx, errs, tg3__idx_ok(tarr[tk].value, m->accessors_count),
                                         "/meshes", "meshes[%u].primitives[%u].targets[%u][%u] %d out of range [0,%u)",
                                         i, j, ti, tk, tarr[tk].value, m->accessors_count);
                }
            }
        }
    }
    for (i = 0; i < m->nodes_count && errs < TG3__IDX_ERR_CAP; ++i) {
        const tg3_node *n = &m->nodes[i];
        uint32_t k;
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(n->mesh, m->meshes_count),
                             "/nodes", "nodes[%u].mesh %d out of range [0,%u)", i, n->mesh, m->meshes_count);
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(n->skin, m->skins_count),
                             "/nodes", "nodes[%u].skin %d out of range [0,%u)", i, n->skin, m->skins_count);
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(n->camera, m->cameras_count),
                             "/nodes", "nodes[%u].camera %d out of range [0,%u)", i, n->camera, m->cameras_count);
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(n->light, m->lights_count),
                             "/nodes", "nodes[%u].light %d out of range [0,%u)", i, n->light, m->lights_count);
        for (k = 0; k < n->children_count && errs < TG3__IDX_ERR_CAP; ++k) {
            errs = tg3__idx_rep2(ctx, errs, tg3__idx_ok(n->children[k], m->nodes_count),
                                 "/nodes", "nodes[%u].children[%u] %d out of range [0,%u)",
                                 i, k, n->children[k], m->nodes_count);
        }
    }
    for (i = 0; i < m->textures_count && errs < TG3__IDX_ERR_CAP; ++i) {
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(m->textures[i].source, m->images_count),
                             "/textures", "textures[%u].source %d out of range [0,%u)",
                             i, m->textures[i].source, m->images_count);
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(m->textures[i].sampler, m->samplers_count),
                             "/textures", "textures[%u].sampler %d out of range [0,%u)",
                             i, m->textures[i].sampler, m->samplers_count);
    }
    for (i = 0; i < m->images_count && errs < TG3__IDX_ERR_CAP; ++i) {
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(m->images[i].buffer_view, m->buffer_views_count),
                             "/images", "images[%u].bufferView %d out of range [0,%u)",
                             i, m->images[i].buffer_view, m->buffer_views_count);
    }
    for (i = 0; i < m->skins_count && errs < TG3__IDX_ERR_CAP; ++i) {
        const tg3_skin *s = &m->skins[i];
        uint32_t k;
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(s->inverse_bind_matrices, m->accessors_count),
                             "/skins", "skins[%u].inverseBindMatrices %d out of range [0,%u)",
                             i, s->inverse_bind_matrices, m->accessors_count);
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(s->skeleton, m->nodes_count),
                             "/skins", "skins[%u].skeleton %d out of range [0,%u)",
                             i, s->skeleton, m->nodes_count);
        for (k = 0; k < s->joints_count && errs < TG3__IDX_ERR_CAP; ++k) {
            errs = tg3__idx_rep2(ctx, errs, tg3__idx_ok(s->joints[k], m->nodes_count),
                                 "/skins", "skins[%u].joints[%u] %d out of range [0,%u)",
                                 i, k, s->joints[k], m->nodes_count);
        }
    }
    for (i = 0; i < m->animations_count && errs < TG3__IDX_ERR_CAP; ++i) {
        const tg3_animation *an = &m->animations[i];
        uint32_t k;
        for (k = 0; k < an->channels_count && errs < TG3__IDX_ERR_CAP; ++k) {
            errs = tg3__idx_rep2(ctx, errs, tg3__idx_ok(an->channels[k].sampler, an->samplers_count),
                                 "/animations", "animations[%u].channels[%u].sampler %d out of range [0,%u)",
                                 i, k, an->channels[k].sampler, an->samplers_count);
            errs = tg3__idx_rep2(ctx, errs, tg3__opt_idx_ok(an->channels[k].target.node, m->nodes_count),
                                 "/animations", "animations[%u].channels[%u].target.node %d out of range [0,%u)",
                                 i, k, an->channels[k].target.node, m->nodes_count);
        }
        for (k = 0; k < an->samplers_count && errs < TG3__IDX_ERR_CAP; ++k) {
            errs = tg3__idx_rep2(ctx, errs, tg3__idx_ok(an->samplers[k].input, m->accessors_count),
                                 "/animations", "animations[%u].samplers[%u].input %d out of range [0,%u)",
                                 i, k, an->samplers[k].input, m->accessors_count);
            errs = tg3__idx_rep2(ctx, errs, tg3__idx_ok(an->samplers[k].output, m->accessors_count),
                                 "/animations", "animations[%u].samplers[%u].output %d out of range [0,%u)",
                                 i, k, an->samplers[k].output, m->accessors_count);
        }
    }
    for (i = 0; i < m->scenes_count && errs < TG3__IDX_ERR_CAP; ++i) {
        const tg3_scene *s = &m->scenes[i];
        uint32_t k;
        for (k = 0; k < s->nodes_count && errs < TG3__IDX_ERR_CAP; ++k) {
            errs = tg3__idx_rep2(ctx, errs, tg3__idx_ok(s->nodes[k], m->nodes_count),
                                 "/scenes", "scenes[%u].nodes[%u] %d out of range [0,%u)",
                                 i, k, s->nodes[k], m->nodes_count);
        }
        for (k = 0; k < s->audio_emitters_count && errs < TG3__IDX_ERR_CAP; ++k) {
            errs = tg3__idx_rep2(ctx, errs, tg3__idx_ok(s->audio_emitters[k], m->audio_emitters_count),
                                 "/scenes", "scenes[%u].audio_emitters[%u] %d out of range [0,%u)",
                                 i, k, s->audio_emitters[k], m->audio_emitters_count);
        }
    }
    /* Extension index fields (KHR_audio, MSFT_lod). */
    for (i = 0; i < m->nodes_count && errs < TG3__IDX_ERR_CAP; ++i) {
        const tg3_node *n = &m->nodes[i];
        uint32_t k;
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(n->emitter, m->audio_emitters_count),
                             "/nodes", "nodes[%u].emitter %d out of range [0,%u)",
                             i, n->emitter, m->audio_emitters_count);
        for (k = 0; k < n->lods_count && errs < TG3__IDX_ERR_CAP; ++k) {
            errs = tg3__idx_rep2(ctx, errs, tg3__idx_ok(n->lods[k], m->nodes_count),
                                 "/nodes", "nodes[%u].lods[%u] %d out of range [0,%u)",
                                 i, k, n->lods[k], m->nodes_count);
        }
    }
    for (i = 0; i < m->materials_count && errs < TG3__IDX_ERR_CAP; ++i) {
        const tg3_material *mat = &m->materials[i];
        uint32_t k;
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(mat->pbr_metallic_roughness.base_color_texture.index, m->textures_count),
                             "/materials", "materials[%u].baseColorTexture.index %d out of range [0,%u)",
                             i, mat->pbr_metallic_roughness.base_color_texture.index, m->textures_count);
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(mat->pbr_metallic_roughness.metallic_roughness_texture.index, m->textures_count),
                             "/materials", "materials[%u].metallicRoughnessTexture.index %d out of range [0,%u)",
                             i, mat->pbr_metallic_roughness.metallic_roughness_texture.index, m->textures_count);
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(mat->normal_texture.index, m->textures_count),
                             "/materials", "materials[%u].normalTexture.index %d out of range [0,%u)",
                             i, mat->normal_texture.index, m->textures_count);
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(mat->occlusion_texture.index, m->textures_count),
                             "/materials", "materials[%u].occlusionTexture.index %d out of range [0,%u)",
                             i, mat->occlusion_texture.index, m->textures_count);
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(mat->emissive_texture.index, m->textures_count),
                             "/materials", "materials[%u].emissiveTexture.index %d out of range [0,%u)",
                             i, mat->emissive_texture.index, m->textures_count);
        for (k = 0; k < mat->lods_count && errs < TG3__IDX_ERR_CAP; ++k) {
            errs = tg3__idx_rep2(ctx, errs, tg3__idx_ok(mat->lods[k], m->materials_count),
                                 "/materials", "materials[%u].lods[%u] %d out of range [0,%u)",
                                 i, k, mat->lods[k], m->materials_count);
        }
    }
    for (i = 0; i < m->audio_sources_count && errs < TG3__IDX_ERR_CAP; ++i) {
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(m->audio_sources[i].buffer_view, m->buffer_views_count),
                             "/extensions/KHR_audio/sources",
                             "audio_sources[%u].bufferView %d out of range [0,%u)",
                             i, m->audio_sources[i].buffer_view, m->buffer_views_count);
    }
    for (i = 0; i < m->audio_emitters_count && errs < TG3__IDX_ERR_CAP; ++i) {
        errs = tg3__idx_rep1(ctx, errs, tg3__opt_idx_ok(m->audio_emitters[i].source, m->audio_sources_count),
                             "/extensions/KHR_audio/emitters",
                             "audio_emitters[%u].source %d out of range [0,%u)",
                             i, m->audio_emitters[i].source, m->audio_sources_count);
    }
    for (i = 0; i < m->thumbnails_count && errs < TG3__IDX_ERR_CAP; ++i) {
        errs = tg3__idx_rep1(ctx, errs, tg3__idx_ok(m->thumbnails[i], m->images_count),
                             "/thumbnails", "thumbnails[%u] %d out of range [0,%u)",
                             i, m->thumbnails[i], m->images_count);
    }

    /* The verdict comes from the verified predicate; the loops above only
     * produce the human-readable messages. */
    if (!tg3__indices_ok(m)) {
        if (errs == 0) {
            tg3__error_push(ctx->errors, TG3_SEVERITY_ERROR, TG3_ERR_INVALID_INDEX,
                            "An index field is out of range", NULL, -1);
        }
        return 0;
    }
    return errs == 0;
}

/* Reports a byte range [off, off+len) that does not fit in a bufferView of
 * length bv_len; returns whether it fits (the verified tg3__range_fits). */
static int32_t tg3__rep_range(tg3__parse_ctx *ctx, uint64_t off, uint64_t len,
                              uint64_t bv_len, const char *what) {
    if (tg3__range_fits(off, len, bv_len)) return 1;
    tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                     TG3_ERR_INVALID_ACCESSOR, "/accessors",
                     "%s byte range [%llu,%llu) exceeds bufferView length %llu",
                     what, (unsigned long long)off,
                     (unsigned long long)(off > UINT64_MAX - len ? UINT64_MAX : off + len),
                     (unsigned long long)bv_len);
    return 0;
}

/* Diagnostic pass for the range rules.  Every check reuses a verified
 * predicate of tg3__ranges_ok (or its arithmetic); messages go to the error
 * stack only, and the returned flag is discarded by tg3__validate_model. */
static int32_t tg3__validate_resources(tg3__parse_ctx *ctx, const tg3_model *m) {
    uint32_t i;
    int32_t ok = 1;
    int32_t pred_ok;
    const tg3_buffer *b;
    const tg3_buffer_view *bv;
    const tg3_accessor *a;
    int32_t cs;
    int32_t nc;
    uint64_t elem;
    uint64_t stride;
    uint64_t k;
    uint64_t span;
    uint64_t n;
    int32_t isz;
    int32_t fits;

    for (i = 0; i < m->buffers_count; ++i) {
        b = &m->buffers[i];
        if (!tg3__buffer_ok(b)) {
            tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                             TG3_ERR_BUFFER_SIZE_MISMATCH, "/buffers",
                             "buffers[%u].byteLength %llu exceeds loaded data size %llu",
                             i, (unsigned long long)b->byte_length,
                             (unsigned long long)b->data.count);
            ok = 0;
        }
    }

    for (i = 0; i < m->buffer_views_count; ++i) {
        bv = &m->buffer_views[i];
        if (!tg3__buffer_view_ok(m, bv)) {
            tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                             TG3_ERR_INVALID_BUFFER_VIEW, "/bufferViews",
                             "bufferViews[%u] byte range exceeds buffers[%d].byteLength",
                             i, bv->buffer);
            ok = 0;
        }
    }

    for (i = 0; i < m->accessors_count; ++i) {
        a = &m->accessors[i];
        if (!tg3__ct_ok_for_accessor(a->component_type)) {
            tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                             TG3_ERR_INVALID_ACCESSOR, "/accessors",
                             "accessors[%u].componentType %d is invalid",
                             i, a->component_type);
            ok = 0;
            continue;
        }
        cs = tg3_component_size(a->component_type);
        nc = tg3_num_components(a->type);
        if (cs <= 0 || nc <= 0) {
            tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                             TG3_ERR_INVALID_ACCESSOR, "/accessors",
                             "accessors[%u].type %d is invalid", i, a->type);
            ok = 0;
            continue;
        }
        /* cs <= 4 and nc <= 16: the element size cannot overflow. */
        elem = (uint64_t)cs * (uint64_t)nc;
        if (a->buffer_view >= 0 && (uint32_t)a->buffer_view < m->buffer_views_count) {
            bv = &m->buffer_views[a->buffer_view];
            stride = bv->byte_stride ? (uint64_t)bv->byte_stride : elem;
            span = 0;
            k = a->count > 0 ? a->count - 1u : 0;
            if (stride < elem ||
                (a->count > 0 &&
                 ((k != 0 && stride > UINT64_MAX / k) || k * stride > UINT64_MAX - elem))) {
                tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                                 TG3_ERR_INVALID_ACCESSOR, "/accessors",
                                 "accessors[%u] byte stride/count overflows", i);
                ok = 0;
            } else {
                if (a->count > 0) span = k * stride + elem;
                fits = tg3__rep_range(ctx, a->byte_offset, span, bv->byte_length, "accessor");
                if (!fits) ok = 0;
            }
        }
        if (a->sparse.is_sparse) {
            if (!tg3__sparse_count_ok(a->sparse.count, a->count)) {
                tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                                 TG3_ERR_INVALID_ACCESSOR, "/accessors",
                                 "accessors[%u].sparse.count %d is invalid",
                                 i, a->sparse.count);
                ok = 0;
                continue;
            }
            n = (uint64_t)a->sparse.count;
            if (!tg3__ct_ok_for_sparse_index(a->sparse.indices.component_type)) {
                tg3__error_pushf(ctx->errors, ctx->arena, TG3_SEVERITY_ERROR,
                                 TG3_ERR_INVALID_ACCESSOR, "/accessors",
                                 "accessors[%u].sparse.indices.componentType %d is invalid",
                                 i, a->sparse.indices.component_type);
                ok = 0;
            }
            if (a->sparse.indices.buffer_view >= 0 &&
                (uint32_t)a->sparse.indices.buffer_view < m->buffer_views_count) {
                bv = &m->buffer_views[a->sparse.indices.buffer_view];
                isz = tg3_component_size(a->sparse.indices.component_type);
                if (isz <= 0 || (n != 0 && (uint64_t)isz > UINT64_MAX / n)) {
                    ok = 0;
                } else {
                    fits = tg3__rep_range(ctx, a->sparse.indices.byte_offset,
                                          n * (uint64_t)isz, bv->byte_length,
                                          "sparse indices");
                    if (!fits) ok = 0;
                }
            }
            if (a->sparse.values.buffer_view >= 0 &&
                (uint32_t)a->sparse.values.buffer_view < m->buffer_views_count) {
                bv = &m->buffer_views[a->sparse.values.buffer_view];
                if (n != 0 && elem > UINT64_MAX / n) {
                    ok = 0;
                } else {
                    fits = tg3__rep_range(ctx, a->sparse.values.byte_offset, n * elem,
                                          bv->byte_length, "sparse values");
                    if (!fits) ok = 0;
                }
            }
        }
    }

    /* Verdict from the verified predicate (see tg3__ranges_ok); `ok` only
     * reflects whether this reporting pass found something to say. */
    pred_ok = tg3__ranges_ok(m);
    if (!pred_ok && ok) {
        tg3__error_push(ctx->errors, TG3_SEVERITY_ERROR, TG3_ERR_INVALID_ACCESSOR,
                        "An accessor/bufferView byte range is out of bounds", NULL, -1);
    }
    return ok && pred_ok;
}

/* ---- Verified core: spec-conformance rules ---------------------------------
 * Each tg3__spec_*_mask function is pure and returns a bitmask of violated
 * rules for one object. The bit assignments and predicates are mirrored
 * one-to-one by formal/GlTF/Validate.lean (GlTF.Validate.*Mask); keep the two
 * in sync. Floating-point comparisons are IEEE-754 comparisons (NaN fails
 * every range check). */
#define TG3__R_BUFFER_LENGTH        (1u << 0)

#define TG3__R_BV_LENGTH            (1u << 0)
#define TG3__R_BV_STRIDE            (1u << 1)
#define TG3__R_BV_TARGET            (1u << 2)

#define TG3__R_ACC_COUNT            (1u << 0)
#define TG3__R_ACC_MINMAX           (1u << 1)
#define TG3__R_ACC_ALIGN            (1u << 2)
#define TG3__R_ACC_NORMALIZED       (1u << 3)
#define TG3__R_ACC_SPARSE_COUNT     (1u << 4)

#define TG3__R_MESH_NO_PRIMITIVES   (1u << 0)
#define TG3__R_MESH_MODE            (1u << 1)

#define TG3__R_MAT_ALPHA_MODE       (1u << 0)
#define TG3__R_MAT_ALPHA_CUTOFF     (1u << 1)
#define TG3__R_MAT_FACTOR_RANGE     (1u << 2)
#define TG3__R_MAT_TEXCOORD         (1u << 3)

#define TG3__R_CAM_TYPE             (1u << 0)
#define TG3__R_CAM_PARAMS           (1u << 1)

#define TG3__R_SAMPLER_MAG          (1u << 0)
#define TG3__R_SAMPLER_MIN          (1u << 1)
#define TG3__R_SAMPLER_WRAP         (1u << 2)

#define TG3__R_SKIN_NO_JOINTS       (1u << 0)

#define TG3__R_LIGHT_TYPE           (1u << 0)
#define TG3__R_LIGHT_RANGE          (1u << 1)

#define TG3__R_ANIM_NO_CHANNELS     (1u << 0)
#define TG3__R_ANIM_NO_SAMPLERS     (1u << 1)
#define TG3__R_ANIM_PATH            (1u << 2)
#define TG3__R_ANIM_INTERPOLATION   (1u << 3)

#define TG3__R_MODEL_EXT_REQUIRED   (1u << 0)

static int tg3__unit_interval(double x) { return x >= 0.0 && x <= 1.0; }

static uint32_t tg3__spec_buffer_mask(const tg3_buffer *b) {
    uint32_t r = 0;
    if (b->byte_length < 1u) r |= TG3__R_BUFFER_LENGTH;
    return r;
}

static uint32_t tg3__spec_buffer_view_mask(const tg3_buffer_view *bv) {
    uint32_t r = 0;
    if (bv->byte_length < 1u) r |= TG3__R_BV_LENGTH;
    if (bv->byte_stride != 0u &&
        (bv->byte_stride < 4u || bv->byte_stride > 252u || (bv->byte_stride & 3u) != 0u)) {
        r |= TG3__R_BV_STRIDE;
    }
    if (bv->target != 0 && bv->target != TG3_TARGET_ARRAY_BUFFER &&
        bv->target != TG3_TARGET_ELEMENT_ARRAY_BUFFER) {
        r |= TG3__R_BV_TARGET;
    }
    return r;
}

static uint32_t tg3__spec_accessor_mask(const tg3_accessor *a) {
    uint32_t r = 0;
    int32_t nc = tg3_num_components(a->type);
    int32_t cs = tg3_component_size(a->component_type);
    if (a->count < 1u) r |= TG3__R_ACC_COUNT;
    if ((a->min_values_count != 0u && (nc < 0 || a->min_values_count != (uint32_t)nc)) ||
        (a->max_values_count != 0u && (nc < 0 || a->max_values_count != (uint32_t)nc))) {
        r |= TG3__R_ACC_MINMAX;
    }
    if (cs > 0 && (a->byte_offset % (uint64_t)cs) != 0u) r |= TG3__R_ACC_ALIGN;
    if (a->normalized && (a->component_type == TG3_COMPONENT_TYPE_FLOAT ||
                          a->component_type == TG3_COMPONENT_TYPE_UNSIGNED_INT)) {
        r |= TG3__R_ACC_NORMALIZED;
    }
    if (a->sparse.is_sparse && a->sparse.count < 1) r |= TG3__R_ACC_SPARSE_COUNT;
    return r;
}

static uint32_t tg3__spec_mesh_mask(const tg3_mesh *me) {
    uint32_t r = 0;
    uint32_t j;
    if (me->primitives_count == 0u) r |= TG3__R_MESH_NO_PRIMITIVES;
    for (j = 0; j < me->primitives_count; ++j) {
        int32_t mode = me->primitives[j].mode;
        if (mode != -1 && (mode < 0 || mode > 6)) r |= TG3__R_MESH_MODE;
    }
    return r;
}

static uint32_t tg3__spec_material_mask(const tg3_material *m) {
    uint32_t r = 0;
    uint32_t k;
    const tg3_pbr_metallic_roughness *pbr = &m->pbr_metallic_roughness;
    if (m->alpha_mode.len != 0u &&
        !tg3__str_eq_cstr(&m->alpha_mode, "OPAQUE") &&
        !tg3__str_eq_cstr(&m->alpha_mode, "MASK") &&
        !tg3__str_eq_cstr(&m->alpha_mode, "BLEND")) {
        r |= TG3__R_MAT_ALPHA_MODE;
    }
    if (!(m->alpha_cutoff >= 0.0)) r |= TG3__R_MAT_ALPHA_CUTOFF;
    for (k = 0; k < 4u; ++k) {
        if (!tg3__unit_interval(pbr->base_color_factor[k])) r |= TG3__R_MAT_FACTOR_RANGE;
    }
    for (k = 0; k < 3u; ++k) {
        if (!tg3__unit_interval(m->emissive_factor[k])) r |= TG3__R_MAT_FACTOR_RANGE;
    }
    if (!tg3__unit_interval(pbr->metallic_factor) ||
        !tg3__unit_interval(pbr->roughness_factor) ||
        !tg3__unit_interval(m->occlusion_texture.strength)) {
        r |= TG3__R_MAT_FACTOR_RANGE;
    }
    if (pbr->base_color_texture.tex_coord < 0 ||
        pbr->metallic_roughness_texture.tex_coord < 0 ||
        m->normal_texture.tex_coord < 0 ||
        m->occlusion_texture.tex_coord < 0 ||
        m->emissive_texture.tex_coord < 0) {
        r |= TG3__R_MAT_TEXCOORD;
    }
    return r;
}

static uint32_t tg3__spec_camera_mask(const tg3_camera *c) {
    uint32_t r = 0;
    if (tg3__str_eq_cstr(&c->type, "perspective")) {
        const tg3_perspective_camera *p = &c->perspective;
        if (!(p->yfov > 0.0) || !(p->znear > 0.0) ||
            !(p->zfar == 0.0 || p->zfar > p->znear) || !(p->aspect_ratio >= 0.0)) {
            r |= TG3__R_CAM_PARAMS;
        }
    } else if (tg3__str_eq_cstr(&c->type, "orthographic")) {
        const tg3_orthographic_camera *o = &c->orthographic;
        if (!(o->xmag != 0.0) || !(o->ymag != 0.0) || !(o->znear >= 0.0) ||
            !(o->zfar > o->znear)) {
            r |= TG3__R_CAM_PARAMS;
        }
    } else {
        r |= TG3__R_CAM_TYPE;
    }
    return r;
}

static uint32_t tg3__spec_sampler_mask(const tg3_sampler *s) {
    uint32_t r = 0;
    if (s->mag_filter != -1 && s->mag_filter != TG3_TEXTURE_FILTER_NEAREST &&
        s->mag_filter != TG3_TEXTURE_FILTER_LINEAR) {
        r |= TG3__R_SAMPLER_MAG;
    }
    if (s->min_filter != -1 &&
        (s->min_filter < TG3_TEXTURE_FILTER_NEAREST ||
         (s->min_filter > TG3_TEXTURE_FILTER_LINEAR &&
          s->min_filter < TG3_TEXTURE_FILTER_NEAREST_MIPMAP_NEAREST) ||
         s->min_filter > TG3_TEXTURE_FILTER_LINEAR_MIPMAP_LINEAR)) {
        r |= TG3__R_SAMPLER_MIN;
    }
    if ((s->wrap_s != TG3_TEXTURE_WRAP_REPEAT && s->wrap_s != TG3_TEXTURE_WRAP_CLAMP_TO_EDGE &&
         s->wrap_s != TG3_TEXTURE_WRAP_MIRRORED_REPEAT) ||
        (s->wrap_t != TG3_TEXTURE_WRAP_REPEAT && s->wrap_t != TG3_TEXTURE_WRAP_CLAMP_TO_EDGE &&
         s->wrap_t != TG3_TEXTURE_WRAP_MIRRORED_REPEAT)) {
        r |= TG3__R_SAMPLER_WRAP;
    }
    return r;
}

static uint32_t tg3__spec_skin_mask(const tg3_skin *s) {
    return s->joints_count == 0u ? TG3__R_SKIN_NO_JOINTS : 0u;
}

static uint32_t tg3__spec_light_mask(const tg3_light *l) {
    uint32_t r = 0;
    if (!tg3__str_eq_cstr(&l->type, "directional") &&
        !tg3__str_eq_cstr(&l->type, "point") &&
        !tg3__str_eq_cstr(&l->type, "spot")) {
        r |= TG3__R_LIGHT_TYPE;
    }
    if (!(l->range >= 0.0)) r |= TG3__R_LIGHT_RANGE;
    return r;
}

static uint32_t tg3__spec_animation_mask(const tg3_animation *an) {
    uint32_t r = 0;
    uint32_t k;
    if (an->channels_count == 0u) r |= TG3__R_ANIM_NO_CHANNELS;
    if (an->samplers_count == 0u) r |= TG3__R_ANIM_NO_SAMPLERS;
    for (k = 0; k < an->channels_count; ++k) {
        const tg3_str *p = &an->channels[k].target.path;
        if (!tg3__str_eq_cstr(p, "translation") && !tg3__str_eq_cstr(p, "rotation") &&
            !tg3__str_eq_cstr(p, "scale") && !tg3__str_eq_cstr(p, "weights") &&
            !tg3__str_eq_cstr(p, "pointer")) {
            r |= TG3__R_ANIM_PATH;
        }
    }
    for (k = 0; k < an->samplers_count; ++k) {
        const tg3_str *ip = &an->samplers[k].interpolation;
        if (ip->len != 0u && !tg3__str_eq_cstr(ip, "LINEAR") &&
            !tg3__str_eq_cstr(ip, "STEP") && !tg3__str_eq_cstr(ip, "CUBICSPLINE")) {
            r |= TG3__R_ANIM_INTERPOLATION;
        }
    }
    return r;
}

static uint32_t tg3__spec_model_mask(const tg3_model *m) {
    uint32_t r = 0;
    uint32_t i, j;
    for (i = 0; i < m->extensions_required_count; ++i) {
        int found = 0;
        for (j = 0; j < m->extensions_used_count && !found; ++j) {
            if (tg3__str_eq(&m->extensions_required[i], &m->extensions_used[j])) found = 1;
        }
        if (!found) r |= TG3__R_MODEL_EXT_REQUIRED;
    }
    return r;
}

/* Rule messages, by object kind and rule bit index (bit k of a mask is
 * rule k). Written as a switch over literals so the reporting pass stays in
 * the MiniC-translatable subset (no global tables). */
#define TG3__SPEC_KIND_MODEL     0u
#define TG3__SPEC_KIND_BUFFER    1u
#define TG3__SPEC_KIND_BV        2u
#define TG3__SPEC_KIND_ACC       3u
#define TG3__SPEC_KIND_MESH      4u
#define TG3__SPEC_KIND_MAT       5u
#define TG3__SPEC_KIND_CAM       6u
#define TG3__SPEC_KIND_SAMPLER   7u
#define TG3__SPEC_KIND_SKIN      8u
#define TG3__SPEC_KIND_LIGHT     9u
#define TG3__SPEC_KIND_ANIM     10u

static const char *tg3__spec_rule_msg(uint32_t kind, uint32_t k) {
    switch (kind * 16u + k) {
    case 0u:   return "every extensionsRequired entry must be in extensionsUsed";
    case 16u:  return "byteLength must be >= 1";
    case 32u:  return "byteLength must be >= 1";
    case 33u:  return "byteStride must be a multiple of 4 in [4,252]";
    case 34u:  return "target must be 34962 or 34963";
    case 48u:  return "count must be >= 1";
    case 49u:  return "min/max must have one entry per component";
    case 50u:  return "byteOffset must be a multiple of the component size";
    case 51u:  return "normalized must be false for FLOAT and UNSIGNED_INT";
    case 52u:  return "sparse.count must be >= 1";
    case 64u:  return "primitives must not be empty";
    case 65u:  return "primitive mode must be in [0,6]";
    case 80u:  return "alphaMode must be OPAQUE, MASK or BLEND";
    case 81u:  return "alphaCutoff must be >= 0";
    case 82u:  return "color/metallic/roughness/strength factors must be in [0,1]";
    case 83u:  return "texCoord must be >= 0";
    case 96u:  return "type must be perspective or orthographic";
    case 97u:  return "projection parameters out of range";
    case 112u: return "magFilter must be 9728 or 9729";
    case 113u: return "minFilter must be one of 9728,9729,9984..9987";
    case 114u: return "wrapS/wrapT must be 33071, 33648 or 10497";
    case 128u: return "joints must not be empty";
    case 144u: return "type must be directional, point or spot";
    case 145u: return "range must be >= 0";
    case 160u: return "channels must not be empty";
    case 161u: return "samplers must not be empty";
    case 162u: return "channel target.path is invalid";
    case 163u: return "sampler interpolation must be LINEAR, STEP or CUBICSPLINE";
    default:   return NULL;
    }
}

#define TG3__SPEC_REPORT_CAP 64u

/* Push one diagnostic per violated rule of `mask` while fewer than
 * TG3__SPEC_REPORT_CAP have been pushed; returns the updated push count.
 * Reporting only: the verdict is tg3__spec_ok. */
static uint32_t tg3__spec_report(tg3__parse_ctx *ctx, int32_t sev, uint32_t reported,
                                 uint32_t mask, uint32_t kind, const char *path,
                                 const char *what, uint32_t index) {
    uint32_t k;
    if (!mask) return reported;
    for (k = 0; k < 16u; ++k) {
        const char *msg = tg3__spec_rule_msg(kind, k);
        if (!msg) break;
        if (!(mask & (1u << k))) continue;
        if (reported < TG3__SPEC_REPORT_CAP) {
            reported = reported + 1u;
            tg3__error_pushf(ctx->errors, ctx->arena, (tg3_severity)sev,
                             TG3_ERR_INVALID_VALUE, path, "%s[%u]: %s",
                             what, index, msg);
        }
    }
    return reported;
}

/* Pushes spec-rule violations as warnings (TG3_PERMISSIVE) or errors
 * (TG3_STRICT), at most TG3__SPEC_REPORT_CAP of them. */
static void tg3__validate_spec(tg3__parse_ctx *ctx, const tg3_model *m) {
    uint32_t i;
    uint32_t n = 0;
    int32_t sev = ctx->opts.strictness == TG3_STRICT ? (int32_t)TG3_SEVERITY_ERROR
                                                     : (int32_t)TG3_SEVERITY_WARNING;
    n = tg3__spec_report(ctx, sev, n, tg3__spec_model_mask(m), TG3__SPEC_KIND_MODEL, "/", "model", 0u);
    for (i = 0; i < m->buffers_count; ++i)
        n = tg3__spec_report(ctx, sev, n, tg3__spec_buffer_mask(&m->buffers[i]), TG3__SPEC_KIND_BUFFER, "/buffers", "buffers", i);
    for (i = 0; i < m->buffer_views_count; ++i)
        n = tg3__spec_report(ctx, sev, n, tg3__spec_buffer_view_mask(&m->buffer_views[i]), TG3__SPEC_KIND_BV, "/bufferViews", "bufferViews", i);
    for (i = 0; i < m->accessors_count; ++i)
        n = tg3__spec_report(ctx, sev, n, tg3__spec_accessor_mask(&m->accessors[i]), TG3__SPEC_KIND_ACC, "/accessors", "accessors", i);
    for (i = 0; i < m->meshes_count; ++i)
        n = tg3__spec_report(ctx, sev, n, tg3__spec_mesh_mask(&m->meshes[i]), TG3__SPEC_KIND_MESH, "/meshes", "meshes", i);
    for (i = 0; i < m->materials_count; ++i)
        n = tg3__spec_report(ctx, sev, n, tg3__spec_material_mask(&m->materials[i]), TG3__SPEC_KIND_MAT, "/materials", "materials", i);
    for (i = 0; i < m->cameras_count; ++i)
        n = tg3__spec_report(ctx, sev, n, tg3__spec_camera_mask(&m->cameras[i]), TG3__SPEC_KIND_CAM, "/cameras", "cameras", i);
    for (i = 0; i < m->samplers_count; ++i)
        n = tg3__spec_report(ctx, sev, n, tg3__spec_sampler_mask(&m->samplers[i]), TG3__SPEC_KIND_SAMPLER, "/samplers", "samplers", i);
    for (i = 0; i < m->skins_count; ++i)
        n = tg3__spec_report(ctx, sev, n, tg3__spec_skin_mask(&m->skins[i]), TG3__SPEC_KIND_SKIN, "/skins", "skins", i);
    for (i = 0; i < m->lights_count; ++i)
        n = tg3__spec_report(ctx, sev, n, tg3__spec_light_mask(&m->lights[i]), TG3__SPEC_KIND_LIGHT,
                             "/extensions/KHR_lights_punctual/lights", "lights", i);
    for (i = 0; i < m->animations_count; ++i)
        n = tg3__spec_report(ctx, sev, n, tg3__spec_animation_mask(&m->animations[i]), TG3__SPEC_KIND_ANIM, "/animations", "animations", i);
}

/* Pure spec-conformance verdict: 1 iff every tg3__spec_*_mask is zero
 * (verified core; tg3__validate_spec only reports). */
static int tg3__spec_ok(const tg3_model *m) {
    uint32_t i;
    if (tg3__spec_model_mask(m) != 0u) return 0;
    for (i = 0; i < m->buffers_count; ++i)
        if (tg3__spec_buffer_mask(&m->buffers[i]) != 0u) return 0;
    for (i = 0; i < m->buffer_views_count; ++i)
        if (tg3__spec_buffer_view_mask(&m->buffer_views[i]) != 0u) return 0;
    for (i = 0; i < m->accessors_count; ++i)
        if (tg3__spec_accessor_mask(&m->accessors[i]) != 0u) return 0;
    for (i = 0; i < m->meshes_count; ++i)
        if (tg3__spec_mesh_mask(&m->meshes[i]) != 0u) return 0;
    for (i = 0; i < m->materials_count; ++i)
        if (tg3__spec_material_mask(&m->materials[i]) != 0u) return 0;
    for (i = 0; i < m->cameras_count; ++i)
        if (tg3__spec_camera_mask(&m->cameras[i]) != 0u) return 0;
    for (i = 0; i < m->samplers_count; ++i)
        if (tg3__spec_sampler_mask(&m->samplers[i]) != 0u) return 0;
    for (i = 0; i < m->skins_count; ++i)
        if (tg3__spec_skin_mask(&m->skins[i]) != 0u) return 0;
    for (i = 0; i < m->lights_count; ++i)
        if (tg3__spec_light_mask(&m->lights[i]) != 0u) return 0;
    for (i = 0; i < m->animations_count; ++i)
        if (tg3__spec_animation_mask(&m->animations[i]) != 0u) return 0;
    return 1;
}

/* Pure validation verdict (verified core): the code of the first failing
 * rule class, mirroring Validate.validate. */
static int32_t tg3__validate_code(const tg3_model *m, int32_t validate_indices,
                                  int32_t validate_ranges, int32_t strict) {
    if (validate_indices && !tg3__indices_ok(m)) return 31; /* TG3_ERR_INVALID_INDEX */
    if (validate_ranges && !tg3__ranges_ok(m)) return 34;   /* TG3_ERR_INVALID_ACCESSOR */
    if (strict && !tg3__spec_ok(m)) return 33;              /* TG3_ERR_INVALID_VALUE */
    return 0;                                               /* TG3_OK */
}

/* Runs all post-parse checks: the reporting passes push diagnostics, and the
 * returned code is the verified verdict tg3__validate_code. */
static tg3_error_code tg3__validate_model(tg3__parse_ctx *ctx, const tg3_model *m) {
    /* Verified end to end (formal GlTF/C/Proofs/T2ValidateModel.lean): the
     * reporting passes only push diagnostics, and the returned code is
     * Validate.validate. */
    tg3_error_code verdict = (tg3_error_code)(tg3__validate_code(m,
        ctx->opts.validate_indices ? 1 : 0, ctx->opts.validate_ranges ? 1 : 0,
        ctx->opts.strictness == TG3_STRICT ? 1 : 0));
    if (ctx->opts.validate_indices) (void)tg3__validate_indices(ctx, m);
    if (ctx->opts.validate_ranges) (void)tg3__validate_resources(ctx, m);
    tg3__validate_spec(ctx, m);
    return verdict;
}

TINYGLTF3_API tg3_error_code tg3_validate(const tg3_model *model,
                                          tg3_strictness strictness,
                                          tg3_error_stack *errors) {
    tg3__parse_ctx ctx;
    if (!model) return TG3_ERR_INVALID_VALUE;
    TINYGLTF3_MEMSET(&ctx, 0, sizeof(ctx));
    ctx.arena = model->arena_;
    ctx.errors = errors;
    tg3_parse_options_init(&ctx.opts);
    ctx.opts.strictness = strictness;
    return tg3__validate_model(&ctx, model);
}

#define TG3__STREAM(section) \
    do { \
        if (ctx->opts.stream) { \
            err = tg3__stream_##section(ctx->opts.stream, model->section, model->section##_count); \
            if (err != TG3_OK) return err; \
        } \
    } while (0)

static tg3_error_code tg3__parse_khr_extensions(tg3__parse_ctx *ctx, const tg3json_value *json_doc,
                                                tg3_model *model) {
    const tg3json_value *ext_it = tg3__json_get(json_doc, "extensions");
    const tg3json_value *lights_ext;
    const tg3json_value *audio_ext;
    tg3_error_code err;
    if (!tg3__json_is_object(ext_it)) return TG3_OK;
    lights_ext = tg3__json_get(ext_it, "KHR_lights_punctual");
    audio_ext = tg3__json_get(ext_it, "KHR_audio");
    if (tg3__json_is_object(lights_ext)) {
        err = tg3__parse_lights(ctx, lights_ext, "lights", &model->lights, &model->lights_count);
        if (err != TG3_OK) return err;
        TG3__STREAM(lights);
    }
    if (tg3__json_is_object(audio_ext)) {
        err = tg3__parse_audio_sources(ctx, audio_ext, "sources", &model->audio_sources, &model->audio_sources_count);
        if (err != TG3_OK) return err;
        err = tg3__parse_audio_emitters(ctx, audio_ext, "emitters", &model->audio_emitters, &model->audio_emitters_count);
        if (err != TG3_OK) return err;
    }
    return TG3_OK;
}

static tg3_error_code tg3__parse_from_json(tg3__parse_ctx *ctx, const tg3json_value *json_doc, tg3_model *model) {
    const tg3json_value *asset_it = tg3__json_get(json_doc, "asset");
    tg3_error_code err;
    if (tg3__json_is_object(asset_it)) {
        tg3__parse_asset(ctx, asset_it, &model->asset);
    } else if (ctx->opts.required_sections & TG3_REQUIRE_VERSION) {
        TG3__CTX_ERROR(ctx, TG3_ERR_MISSING_REQUIRED,
                       "Missing required 'asset' property", "/");
        return TG3_ERR_MISSING_REQUIRED;
    }
    if (ctx->out_of_memory) return TG3_ERR_OUT_OF_MEMORY;
    if (ctx->opts.stream) {
        err = tg3__stream_asset(ctx->opts.stream, &model->asset);
        if (err != TG3_OK) return err;
    }
    tg3__parse_string_array(ctx, json_doc, "extensionsUsed", &model->extensions_used, &model->extensions_used_count, 0, "/");
    tg3__parse_string_array(ctx, json_doc, "extensionsRequired", &model->extensions_required, &model->extensions_required_count, 0, "/");
    tg3__parse_int_array(ctx, json_doc, "thumbnails", &model->thumbnails, &model->thumbnails_count, 0, "/");
    err = tg3__parse_files(ctx, json_doc, "files", &model->files, &model->files_count);
    if (err != TG3_OK) return err;
    model->default_scene = -1;
    tg3__parse_int(ctx, json_doc, "scene", &model->default_scene, 0, "/");

    err = tg3__parse_buffers(ctx, json_doc, "buffers", &model->buffers, &model->buffers_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(buffers);
    err = tg3__parse_buffer_views(ctx, json_doc, "bufferViews", &model->buffer_views, &model->buffer_views_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(buffer_views);
    err = tg3__parse_accessors(ctx, json_doc, "accessors", &model->accessors, &model->accessors_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(accessors);
    err = tg3__parse_meshes(ctx, json_doc, "meshes", &model->meshes, &model->meshes_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(meshes);
    err = tg3__parse_nodes(ctx, json_doc, "nodes", &model->nodes, &model->nodes_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(nodes);
    err = tg3__parse_materials(ctx, json_doc, "materials", &model->materials, &model->materials_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(materials);
    err = tg3__parse_textures(ctx, json_doc, "textures", &model->textures, &model->textures_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(textures);
    err = tg3__parse_samplers(ctx, json_doc, "samplers", &model->samplers, &model->samplers_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(samplers);
    err = tg3__parse_images(ctx, json_doc, "images", &model->images, &model->images_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(images);
    err = tg3__parse_skins(ctx, json_doc, "skins", &model->skins, &model->skins_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(skins);
    err = tg3__parse_animations(ctx, json_doc, "animations", &model->animations, &model->animations_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(animations);
    err = tg3__parse_cameras(ctx, json_doc, "cameras", &model->cameras, &model->cameras_count);
    if (err != TG3_OK) return err;
    TG3__STREAM(cameras);
    err = tg3__parse_scenes(ctx, json_doc, "scenes", &model->scenes, &model->scenes_count);
    if (err != TG3_OK) return err;
    if (model->scenes_count > 1 && tg3__str_eq_cstr(&model->asset.version, "2.1")) {
        tg3__error_push(ctx->errors, TG3_SEVERITY_WARNING, TG3_ERR_INVALID_VALUE,
                        "Multiple scenes are deprecated in glTF 2.1 (spec-unstable)", "/", -1);
    }
    TG3__STREAM(scenes);

    err = tg3__parse_khr_extensions(ctx, json_doc, model);
    if (err != TG3_OK) return err;
    tg3__parse_extras_and_extensions(ctx, json_doc, &model->ext);
    if (ctx->out_of_memory) return TG3_ERR_OUT_OF_MEMORY;
    err = tg3__validate_model(ctx, model);
    if (err != TG3_OK) return err;
    return ctx->has_error ? TG3_ERR_JSON_PARSE : TG3_OK;
}

static void tg3__json_parse_options_from_tg3(const tg3_parse_options *options,
                                             tg3json_parse_options *json_options) {
    tg3__zero(json_options, sizeof(*json_options));
    json_options->depth_limit = TINYGLTF3_MAX_NESTING_DEPTH;
    json_options->memory_budget = options ? (size_t)options->memory.memory_budget : 0;
    json_options->max_single_alloc = options ? (size_t)options->memory.max_single_alloc : 0;
    json_options->max_string_length = TINYGLTF3_MAX_STRING_LENGTH;
    json_options->parse_float32 = options ? options->parse_float32 : 0;
}

/* ---- Verified core: GLB framing -------------------------------------------
 * tg3__glb_frame_parse is pure (no allocation, no globals, no libc calls) and
 * is kept inside the C subset modelled by formal/GlTF/C (see formal/README.md).
 * Its Lean counterpart is GlTF.Glb.parseFrame; keep the two in sync. */
typedef struct tg3__glb_frame {
    uint64_t json_off;
    uint64_t json_len;
    uint64_t bin_off;
    uint64_t bin_len;
    int32_t  has_json;
    int32_t  has_bin;
    int32_t  is64;
} tg3__glb_frame;

static uint32_t tg3__rd_u32le(const uint8_t *p, uint64_t off) {
    return (uint32_t)p[off] | ((uint32_t)p[off + 1u] << 8) |
           ((uint32_t)p[off + 2u] << 16) | ((uint32_t)p[off + 3u] << 24);
}

static uint64_t tg3__rd_u64le(const uint8_t *p, uint64_t off) {
    return (uint64_t)tg3__rd_u32le(p, off) | ((uint64_t)tg3__rd_u32le(p, off + 4u) << 32);
}

/* Precondition: data points to at least `size` readable bytes. */
static tg3_error_code tg3__glb_frame_parse(const uint8_t *data, uint64_t size,
                                           tg3__glb_frame *f) {
    uint32_t version;
    uint32_t chunk_type;
    uint64_t total;
    uint64_t off;
    uint64_t hdr;
    uint64_t clen;
    uint64_t pad;
    f->json_off = 0; f->json_len = 0; f->bin_off = 0; f->bin_len = 0;
    f->has_json = 0; f->has_bin = 0; f->is64 = 0;
    if (size < 12u) return TG3_ERR_GLB_INVALID_HEADER;
    if (data[0] != 0x67u || data[1] != 0x6Cu || data[2] != 0x54u || data[3] != 0x46u) {
        return TG3_ERR_GLB_INVALID_MAGIC;
    }
    version = tg3__rd_u32le(data, 4u);
    if (version == 2u) {
        total = (uint64_t)tg3__rd_u32le(data, 8u);
        off = 12u;
        hdr = 8u;
    } else if (version == 3u) {
        /* glTF 2.1 (spec-unstable): 64-bit total length and chunk lengths. */
        if (size < 16u) return TG3_ERR_GLB_INVALID_HEADER;
        total = tg3__rd_u64le(data, 8u);
        off = 16u;
        hdr = 12u;
        f->is64 = 1;
    } else {
        return TG3_ERR_GLB_INVALID_VERSION;
    }
    if (total != size) return TG3_ERR_GLB_SIZE_MISMATCH;
    /* Invariant: off <= size. All arithmetic below is overflow-free. */
    while (size - off >= hdr) {
        if (hdr == 12u) {
            clen = tg3__rd_u64le(data, off);
            chunk_type = tg3__rd_u32le(data, off + 8u);
        } else {
            clen = (uint64_t)tg3__rd_u32le(data, off);
            chunk_type = tg3__rd_u32le(data, off + 4u);
        }
        off = off + hdr;
        if (clen > size - off) return TG3_ERR_GLB_CHUNK_ERROR;
        if (chunk_type == 0x4E4F534Au) {
            f->json_off = off; f->json_len = clen; f->has_json = 1;
        } else if (chunk_type == 0x004E4942u) {
            f->bin_off = off; f->bin_len = clen; f->has_bin = 1;
        }
        off = off + clen;
        pad = (4u - (off & 3u)) & 3u;
        if (pad > size - off) pad = size - off;
        off = off + pad;
    }
    if (!f->has_json) return TG3_ERR_GLB_CHUNK_ERROR;
    return TG3_OK;
}

/* Verified core: GLB layout for the writer. Computes chunk offsets/lengths
 * (lengths padded to 4 bytes) and the total size. Returns 0 if the container
 * cannot represent the payload (GLB v2 is limited to 2^32-1 bytes). */
/* Verified core: the 4-byte-aligned size of `n` bytes. Written as
 * `(n + 3) / 4 * 4` so it matches `Glb.align4` definitionally (identical to
 * `(n + 3) & ~3` for `n + 3 < 2^64`). */
static uint64_t tg3__glb_align4(uint64_t n) {
    return ((n + 3u) / 4u) * 4u;
}

static int tg3__glb_layout(uint64_t json_len, uint64_t bin_len, int32_t is64,
                           tg3__glb_frame *f, uint64_t *total_out) {
    uint64_t limit;
    uint64_t start;
    uint64_t hdr;
    uint64_t jp;
    uint64_t bp;
    uint64_t total;
    f->json_off = 0; f->json_len = 0; f->bin_off = 0; f->bin_len = 0;
    f->has_json = 0; f->has_bin = 0; f->is64 = is64 ? 1 : 0;
    *total_out = 0;
    if (is64) { limit = 0xFFFFFFFFFFFFFFFFull; start = 16u; hdr = 12u; }
    else      { limit = 0xFFFFFFFFull;         start = 12u; hdr = 8u; }
    if (json_len > limit - 3u) return 0;
    jp = tg3__glb_align4(json_len);
    if (jp > limit - start - hdr) return 0;
    total = start + hdr + jp;
    f->json_off = start + hdr;
    f->json_len = jp;
    f->has_json = 1;
    if (bin_len > 0u) {
        if (bin_len > limit - 3u) return 0;
        bp = tg3__glb_align4(bin_len);
        if (hdr > limit - total || bp > limit - total - hdr) return 0;
        f->bin_off = total + hdr;
        f->bin_len = bp;
        f->has_bin = 1;
        total = total + hdr + bp;
    }
    *total_out = total;
    return 1;
}

static void tg3__wr_u32le(uint8_t *p, uint64_t off, uint32_t v) {
    p[off] = (uint8_t)(v & 0xFFu);
    p[off + 1u] = (uint8_t)((v >> 8) & 0xFFu);
    p[off + 2u] = (uint8_t)((v >> 16) & 0xFFu);
    p[off + 3u] = (uint8_t)((v >> 24) & 0xFFu);
}

static void tg3__wr_u64le(uint8_t *p, uint64_t off, uint64_t v) {
    tg3__wr_u32le(p, off, (uint32_t)(v & 0xFFFFFFFFu));
    tg3__wr_u32le(p, off + 4u, (uint32_t)(v >> 32));
}

/* Verified core: writes the GLB header and chunk headers described by a
 * frame produced by tg3__glb_layout. Precondition: out has `total` bytes. */
/* Verified core: GLB magic ("glTF"). */
static void tg3__glb_write_magic(uint8_t *out) {
    out[0] = 0x67u;
    out[1] = 0x6Cu;
    out[2] = 0x54u;
    out[3] = 0x46u;
}

/* Verified core: GLB v2 (32-bit) container and chunk headers. */
static void tg3__glb_write_header32(uint8_t *out, const tg3__glb_frame *f, uint32_t total) {
    tg3__wr_u32le(out, 4u, 2u);
    tg3__wr_u32le(out, 8u, total);
    tg3__wr_u32le(out, f->json_off - 8u, (uint32_t)f->json_len);
    tg3__wr_u32le(out, f->json_off - 4u, 0x4E4F534Au);
    if (f->has_bin) {
        tg3__wr_u32le(out, f->bin_off - 8u, (uint32_t)f->bin_len);
        tg3__wr_u32le(out, f->bin_off - 4u, 0x004E4942u);
    }
}

/* Verified core: GLB v3 (64-bit, glTF 2.1, spec-unstable) container and chunk
 * headers. */
static void tg3__glb_write_header64(uint8_t *out, const tg3__glb_frame *f, uint64_t total) {
    tg3__wr_u32le(out, 4u, 3u);
    tg3__wr_u64le(out, 8u, total);
    tg3__wr_u64le(out, f->json_off - 12u, f->json_len);
    tg3__wr_u32le(out, f->json_off - 4u, 0x4E4F534Au);
    if (f->has_bin) {
        tg3__wr_u64le(out, f->bin_off - 12u, f->bin_len);
        tg3__wr_u32le(out, f->bin_off - 4u, 0x004E4942u);
    }
}

/* Verified core: writes the GLB header and chunk headers described by `f`. */
static void tg3__glb_write_headers(uint8_t *out, const tg3__glb_frame *f, uint64_t total) {
    tg3__glb_write_magic(out);
    if (f->is64) {
        tg3__glb_write_header64(out, f, total);
    } else {
        tg3__glb_write_header32(out, f, (uint32_t)total);
    }
}



/* Reports why tg3__glb_frame_parse rejected a file. */
static tg3_error_code tg3__glb_frame_error(tg3_error_stack *errors, tg3_error_code err) {
    const char *msg = "GLB chunk exceeds data size or JSON chunk is missing";
    if (err == TG3_ERR_GLB_INVALID_HEADER) msg = "GLB data too small for header";
    else if (err == TG3_ERR_GLB_INVALID_MAGIC) msg = "Invalid GLB magic bytes";
    else if (err == TG3_ERR_GLB_INVALID_VERSION) msg = "Unsupported GLB version (expected 2, or 3 for glTF 2.1)";
    else if (err == TG3_ERR_GLB_SIZE_MISMATCH) msg = "GLB total length does not match data size";
    tg3__error_push(errors, TG3_SEVERITY_ERROR, err, msg, NULL, -1);
    return err;
}

/* Objects of one parse that need an address. The public functions below keep
 * them, the parse context, the JSON root and the GLB frame on their stack; the
 * verified core only gets pointers. */
typedef struct tg3__parse_work {
    tg3_parse_options default_options;
    tg3_allocator allocator;
    tg3json_parse_options json_options;
    const char *error_pos;
} tg3__parse_work;

/* Verified core: sets up the parse context. `bin_data` is only read if
 * `is_binary` is set. */
static void tg3__parse_ctx_init(tg3__parse_ctx *ctx, tg3_arena *arena, tg3_error_stack *errors,
                                const tg3_parse_options *options,
                                const char *base_dir, uint32_t base_dir_len) {
    tg3__zero(ctx, sizeof(*ctx));
    ctx->arena = arena;
    ctx->errors = errors;
    TINYGLTF3_MEMCPY(&ctx->opts, options, sizeof(*options));
    ctx->base_dir = base_dir;
    ctx->base_dir_len = base_dir_len;
}

/* Verified core: parses JSON text into `model`, which has been initialised.
 * `what` is the message for text that is not a JSON object. */
static tg3_error_code tg3__parse_text(tg3__parse_ctx *ctx, tg3json_value *doc, tg3__parse_work *work,
                                      tg3_model *model, tg3_error_stack *errors,
                                      const uint8_t *json, uint64_t json_size,
                                      int32_t is_binary, const uint8_t *bin_data, uint64_t bin_size,
                                      const char *base_dir, uint32_t base_dir_len,
                                      const tg3_parse_options *options, const char *what) {
    tg3_arena *arena;
    const char *error_pos;
    tg3_error_code ret;
    int parsed_ok;
    if (!options) {
        tg3_parse_options_init(&work->default_options);
        options = &work->default_options;
    }
    arena = tg3__arena_create(&options->memory, &work->allocator);
    if (!arena) {
        tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_OUT_OF_MEMORY, "Failed to create arena", NULL, -1);
        return TG3_ERR_OUT_OF_MEMORY;
    }
    /* From here on the arena belongs to the model, also if the parse fails:
     * tg3_model_free is its only owner. */
    model->arena_ = arena;
    tg3__json_parse_options_from_tg3(options, &work->json_options);
    work->error_pos = NULL;
    parsed_ok = tg3json_parse_n_opts((const char *)json, (size_t)json_size,
                                     &work->json_options, doc, &work->error_pos);
    if (!parsed_ok || doc->type != TG3JSON_OBJECT) {
        error_pos = work->error_pos;
        tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_JSON_PARSE, what, NULL,
                        error_pos ? (int64_t)(error_pos - (const char *)json) : -1);
        if (parsed_ok) tg3json_value_free(doc);
        return TG3_ERR_JSON_PARSE;
    }
    tg3__parse_ctx_init(ctx, arena, errors, options, base_dir, base_dir_len);
    ctx->is_binary = is_binary;
    ctx->bin_data = bin_data;
    ctx->bin_size = bin_size;
#if defined(TINYGLTF3_ENABLE_FS) && !defined(TINYGLTF3_NO_STDLIB)
    tg3__set_default_fs(&ctx->opts.fs);
#endif
    ret = tg3__parse_from_json(ctx, doc, model);
    tg3json_value_free(doc);
    return ret;
}

/* Verified core of tg3_parse. */
static tg3_error_code tg3__parse_json_core(tg3__parse_ctx *ctx, tg3json_value *doc, tg3__parse_work *work,
                                           tg3_model *model, tg3_error_stack *errors,
                                           const uint8_t *data, uint64_t size,
                                           const char *base_dir, uint32_t base_dir_len,
                                           const tg3_parse_options *options) {
    tg3_error_code ret;
    if (!model) return TG3_ERR_JSON_PARSE;
    tg3__model_init(model);
    if (!data) return TG3_ERR_JSON_PARSE;
    ret = tg3__parse_text(ctx, doc, work, model, errors, data, size, 0, NULL, 0,
                          base_dir, base_dir_len, options, "Failed to parse JSON");
    return ret;
}

/* Verified core of tg3_parse_glb. The model is initialised before any return
 * so that callers can always pass it to tg3_model_free. */
static tg3_error_code tg3__parse_glb_core(tg3__parse_ctx *ctx, tg3json_value *doc, tg3__parse_work *work,
                                          tg3__glb_frame *frame,
                                          tg3_model *model, tg3_error_stack *errors,
                                          const uint8_t *data, uint64_t size,
                                          const char *base_dir, uint32_t base_dir_len,
                                          const tg3_parse_options *options) {
    const uint8_t *bin_data = NULL;
    uint64_t bin_size = 0;
    tg3_error_code ret;
    if (!model) return TG3_ERR_GLB_INVALID_HEADER;
    tg3__model_init(model);
    if (!data) return TG3_ERR_GLB_INVALID_HEADER;
    ret = tg3__glb_frame_parse(data, size, frame);
    if (ret != TG3_OK) {
        ret = tg3__glb_frame_error(errors, ret);
        return ret;
    }
    if (frame->is64) {
        tg3__error_push(errors, TG3_SEVERITY_WARNING, TG3_ERR_GLB_INVALID_VERSION,
                        "GLB version 3 (glTF 2.1 64-bit container) is spec-unstable", NULL, -1);
    }
    if (frame->has_bin) {
        bin_data = &data[frame->bin_off];
        bin_size = frame->bin_len;
    }
    ret = tg3__parse_text(ctx, doc, work, model, errors, &data[frame->json_off], frame->json_len,
                          1, bin_data, bin_size, base_dir, base_dir_len, options,
                          "Failed to parse GLB JSON chunk");
    return ret;
}

/* Verified core of tg3_parse_auto: GLB if the data starts with "glTF". */
static tg3_error_code tg3__parse_auto_core(tg3__parse_ctx *ctx, tg3json_value *doc, tg3__parse_work *work,
                                           tg3__glb_frame *frame,
                                           tg3_model *model, tg3_error_stack *errors,
                                           const uint8_t *data, uint64_t size,
                                           const char *base_dir, uint32_t base_dir_len,
                                           const tg3_parse_options *options) {
    tg3_error_code ret;
    if (data && size >= 4u && data[0] == 0x67u && data[1] == 0x6Cu && data[2] == 0x54u && data[3] == 0x46u) {
        if (!model) return TG3_ERR_JSON_PARSE;
        ret = tg3__parse_glb_core(ctx, doc, work, frame, model, errors, data, size,
                                  base_dir, base_dir_len, options);
        return ret;
    }
    ret = tg3__parse_json_core(ctx, doc, work, model, errors, data, size,
                               base_dir, base_dir_len, options);
    return ret;
}

TINYGLTF3_API tg3_error_code tg3_parse(tg3_model *model, tg3_error_stack *errors,
                                       const uint8_t *json_data, uint64_t json_size,
                                       const char *base_dir, uint32_t base_dir_len,
                                       const tg3_parse_options *options) {
    tg3__parse_ctx ctx;
    tg3json_value doc;
    tg3__parse_work work;
    tg3__select_allocator(options, &work.allocator);
    return tg3__parse_json_core(&ctx, &doc, &work, model, errors, json_data, json_size,
                                base_dir, base_dir_len, options);
}

TINYGLTF3_API tg3_error_code tg3_parse_glb(tg3_model *model, tg3_error_stack *errors,
                                           const uint8_t *glb_data, uint64_t glb_size,
                                           const char *base_dir, uint32_t base_dir_len,
                                           const tg3_parse_options *options) {
    tg3__parse_ctx ctx;
    tg3json_value doc;
    tg3__parse_work work;
    tg3__glb_frame frame;
    tg3__select_allocator(options, &work.allocator);
    return tg3__parse_glb_core(&ctx, &doc, &work, &frame, model, errors, glb_data, glb_size,
                               base_dir, base_dir_len, options);
}

TINYGLTF3_API tg3_error_code tg3_parse_auto(tg3_model *model, tg3_error_stack *errors,
                                            const uint8_t *data, uint64_t size,
                                            const char *base_dir, uint32_t base_dir_len,
                                            const tg3_parse_options *options) {
    tg3__parse_ctx ctx;
    tg3json_value doc;
    tg3__parse_work work;
    tg3__glb_frame frame;
    tg3__select_allocator(options, &work.allocator);
    return tg3__parse_auto_core(&ctx, &doc, &work, &frame, model, errors, data, size,
                                base_dir, base_dir_len, options);
}

/* Verified core: length of the directory part of a path, without the last
 * separator unless it is the root. */
static uint32_t tg3__dir_len(const char *path, uint32_t path_len) {
    uint32_t i;
    uint32_t n = 0;
    for (i = 0; i < path_len; ++i) {
        if (path[i] == '/' || path[i] == '\\') n = i > 0 ? i : 1u;
    }
    return n;
}

/* The file being parsed: out-parameters of fs.read_file. */
typedef struct tg3__file {
    uint8_t *data;
    uint64_t size;
} tg3__file;

/* Verified core of tg3_parse_file. The file is given back to the callbacks
 * before returning, so the model must not borrow from it: the core clears
 * that option in the caller's copy of the options. */
static tg3_error_code tg3__parse_file_core(tg3__parse_ctx *ctx, tg3json_value *doc, tg3__parse_work *work,
                                           tg3__glb_frame *frame, tg3__file *file,
                                           tg3_model *model, tg3_error_stack *errors,
                                           const char *filename, uint32_t filename_len,
                                           tg3_parse_options *options) {
    uint32_t base_dir_len;
    int32_t ok;
    tg3_error_code ret;
    if (!model) return TG3_ERR_FILE_NOT_FOUND;
    options->borrow_input_buffers = 0;
    tg3__model_init(model);
    if (!filename) return TG3_ERR_FILE_NOT_FOUND;
    if (!options->fs.read_file) {
        tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_FS_NOT_AVAILABLE,
                        "No filesystem callbacks. Define TINYGLTF3_ENABLE_FS or provide fs callbacks.", NULL, -1);
        return TG3_ERR_FS_NOT_AVAILABLE;
    }
    file->data = NULL;
    file->size = 0;
    ok = options->fs.read_file(&file->data, &file->size, filename, filename_len, options->fs.user_data);
    if (!ok || !file->data) {
        tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_FILE_NOT_FOUND,
                        "Failed to read file", NULL, -1);
        return TG3_ERR_FILE_NOT_FOUND;
    }
    base_dir_len = tg3__dir_len(filename, filename_len);
    ret = tg3__parse_auto_core(ctx, doc, work, frame, model, errors, file->data, file->size,
                               filename, base_dir_len, options);
    if (options->fs.free_file) {
        options->fs.free_file(file->data, file->size, options->fs.user_data);
    }
    return ret;
}

TINYGLTF3_API tg3_error_code tg3_parse_file(tg3_model *model, tg3_error_stack *errors,
                                            const char *filename, uint32_t filename_len,
                                            const tg3_parse_options *options) {
    tg3__parse_ctx ctx;
    tg3json_value doc;
    tg3__parse_work work;
    tg3__glb_frame frame;
    tg3__file file;
    tg3_parse_options opts;
    if (options) opts = *options;
    else tg3_parse_options_init(&opts);
#if defined(TINYGLTF3_ENABLE_FS) && !defined(TINYGLTF3_NO_STDLIB)
    tg3__set_default_fs(&opts.fs);
#endif
    tg3__select_allocator(&opts, &work.allocator);
    return tg3__parse_file_core(&ctx, &doc, &work, &frame, &file, model, errors,
                                filename, filename_len, &opts);
}

TINYGLTF3_API void tg3_model_free(tg3_model *model) {
    if (!model) return;
    if (model->arena_) tg3__arena_destroy(model->arena_);
    TINYGLTF3_MEMSET(model, 0, sizeof(*model));
    model->default_scene = -1;
}

static char tg3__b64_char(uint32_t v) {
    if (v < 26u) return (char)('A' + v);
    if (v < 52u) return (char)('a' + (v - 26u));
    if (v < 62u) return (char)('0' + (v - 52u));
    if (v == 62u) return '+';
    return '/';
}

static char *tg3__b64_encode(const uint8_t *input, size_t input_len, size_t *out_len) {
    size_t enc_len = ((input_len + 2u) / 3u) * 4u;
    char *out;
    size_t i;
    size_t j = 0;
    out = (char *)tg3__sys_alloc(enc_len + 1u);
    if (!out) return NULL;
    for (i = 0; i < input_len; i += 3u) {
        uint32_t a = input[i];
        uint32_t b = (i + 1u < input_len) ? input[i + 1u] : 0u;
        uint32_t c = (i + 2u < input_len) ? input[i + 2u] : 0u;
        uint32_t triple = (a << 16u) | (b << 8u) | c;
        out[j + 0u] = tg3__b64_char((triple >> 18u) & 0x3Fu);
        out[j + 1u] = tg3__b64_char((triple >> 12u) & 0x3Fu);
        out[j + 2u] = (i + 1u < input_len) ? tg3__b64_char((triple >> 6u) & 0x3Fu) : '=';
        out[j + 3u] = (i + 2u < input_len) ? tg3__b64_char(triple & 0x3Fu) : '=';
        j += 4u;
    }
    out[j] = '\0';
    if (out_len) *out_len = enc_len;
    return out;
}

static const char *tg3__accessor_type_to_string(int type) {
    switch (type) {
        case TG3_TYPE_SCALAR: return "SCALAR";
        case TG3_TYPE_VEC2: return "VEC2";
        case TG3_TYPE_VEC3: return "VEC3";
        case TG3_TYPE_VEC4: return "VEC4";
        case TG3_TYPE_MAT2: return "MAT2";
        case TG3_TYPE_MAT3: return "MAT3";
        case TG3_TYPE_MAT4: return "MAT4";
        default: return "";
    }
}

static int tg3__json_set_take(tg3json_value *obj, const char *key, tg3json_value *value) {
    int ok;
    ok = tg3json_object_set_take(obj, key, value);
    if (!ok) {
        tg3json_value_free(value);
        return 0;
    }
    return 1;
}

static int tg3__json_push_take(tg3json_value *arr, tg3json_value *value) {
    int ok;
    ok = tg3json_array_append_take(arr, value);
    if (!ok) {
        tg3json_value_free(value);
        return 0;
    }
    return 1;
}

static int tg3__json_set_int(tg3json_value *obj, const char *key, int64_t value) {
    tg3json_value tmp;
    int ok;
    tg3json_value_init_int(&tmp, value);
    ok = tg3__json_set_take(obj, key, &tmp);
    return ok;
}

static int tg3__json_set_real(tg3json_value *obj, const char *key, double value) {
    tg3json_value tmp;
    int ok;
    tg3json_value_init_real(&tmp, value);
    ok = tg3__json_set_take(obj, key, &tmp);
    return ok;
}

static int tg3__json_set_bool(tg3json_value *obj, const char *key, int value) {
    tg3json_value tmp;
    int ok;
    tg3json_value_init_bool(&tmp, value);
    ok = tg3__json_set_take(obj, key, &tmp);
    return ok;
}

static int tg3__json_set_string_n(tg3json_value *obj, const char *key, const char *str, size_t len) {
    tg3json_value tmp;
    int ok;
    ok = tg3json_value_init_string_n(&tmp, str, len);
    if (!ok) return 0;
    ok = tg3__json_set_take(obj, key, &tmp);
    return ok;
}

static int tg3__json_set_string(tg3json_value *obj, const char *key, const char *str) {
    size_t len;
    int ok;
    len = 0;
    if (str) len = TINYGLTF3_STRLEN(str);
    ok = tg3__json_set_string_n(obj, key, str, len);
    return ok;
}

static int tg3__json_array_append_int(tg3json_value *arr, int64_t value) {
    tg3json_value tmp;
    int ok;
    tg3json_value_init_int(&tmp, value);
    ok = tg3__json_push_take(arr, &tmp);
    return ok;
}

static int tg3__json_array_append_real(tg3json_value *arr, double value) {
    tg3json_value tmp;
    int ok;
    tg3json_value_init_real(&tmp, value);
    ok = tg3__json_push_take(arr, &tmp);
    return ok;
}

static tg3json_value *tg3__json_ensure_object(tg3json_value *obj, const char *key) {
    tg3json_value *existing;
    int ok;
    existing = tg3json_object_get_mut(obj, key);
    if (existing) {
        if (existing->type != TG3JSON_OBJECT) return NULL;
        return existing;
    }
    {
        tg3json_value tmp;
        tg3json_value_init_object(&tmp);
        ok = tg3__json_set_take(obj, key, &tmp);
        if (!ok) return NULL;
    }
    existing = tg3json_object_get_mut(obj, key);
    if (!existing || existing->type != TG3JSON_OBJECT) return NULL;
    return existing;
}

/* Child `name` of obj->extensions as an object, created if it is missing. A
 * value of another kind (null after skip_extras_values) is replaced. */
static tg3json_value *tg3__json_ensure_ext(tg3json_value *obj, const char *name) {
    tg3json_value *exts;
    tg3json_value *child;
    tg3json_value tmp;
    int ok;
    exts = tg3__json_ensure_object(obj, "extensions");
    if (!exts) return NULL;
    child = tg3json_object_get_mut(exts, name);
    if (!child || child->type != TG3JSON_OBJECT) {
        tg3json_value_init_object(&tmp);
        ok = tg3__json_set_take(exts, name, &tmp);
        if (!ok) return NULL;
    }
    exts = tg3__json_ensure_object(exts, name);
    return exts;
}

static tg3json_value *tg3__json_ensure_array(tg3json_value *obj, const char *key) {
    tg3json_value *existing;
    int ok;
    existing = tg3json_object_get_mut(obj, key);
    if (existing) {
        if (existing->type != TG3JSON_ARRAY) return NULL;
        return existing;
    }
    {
        tg3json_value tmp;
        tg3json_value_init_array(&tmp);
        ok = tg3__json_set_take(obj, key, &tmp);
        if (!ok) return NULL;
    }
    existing = tg3json_object_get_mut(obj, key);
    if (!existing || existing->type != TG3JSON_ARRAY) return NULL;
    return existing;
}

static int tg3__serialize_str(tg3json_value *o, const char *key, tg3_str val) {
    int ok;
    if (!val.data || val.len == 0) return 1;
    ok = tg3__json_set_string_n(o, key, val.data, val.len);
    return ok;
}

/* A string that the parser requires is written even if it is empty. */
static int tg3__serialize_req_str(tg3json_value *o, const char *key, tg3_str val) {
    const char *p;
    size_t len;
    int ok;
    p = val.data ? val.data : "";
    len = val.data ? val.len : 0;
    ok = tg3__json_set_string_n(o, key, p, len);
    return ok;
}

static int tg3__serialize_int(tg3json_value *o, const char *key, int32_t val,
                              int32_t default_val, int write_defaults) {
    int ok;
    if (val == default_val && !write_defaults) return 1;
    ok = tg3__json_set_int(o, key, val);
    return ok;
}

static int tg3__serialize_uint64(tg3json_value *o, const char *key, uint64_t val,
                                 uint64_t default_val, int write_defaults) {
    int ok;
    if (val == default_val && !write_defaults) return 1;
    ok = tg3__json_set_int(o, key, (int64_t)val);
    return ok;
}

static int tg3__serialize_double(tg3json_value *o, const char *key, double val,
                                 double default_val, int write_defaults) {
    int ok;
    if (val == default_val && !write_defaults) return 1;
    ok = tg3__json_set_real(o, key, val);
    return ok;
}

/* obj->extensions[name][key] = val, or the array of the `count` integers. The
 * other members of the extension stay. */
static int tg3__serialize_ext_int(tg3json_value *o, const char *name, const char *key, int32_t val) {
    tg3json_value *ext;
    int ok;
    if (val < 0) return 1;
    ext = tg3__json_ensure_ext(o, name);
    if (!ext) return 0;
    ok = tg3__json_set_int(ext, key, val);
    return ok;
}

static int tg3__serialize_bool(tg3json_value *o, const char *key, int32_t val,
                               int32_t default_val, int write_defaults) {
    int ok;
    if (val == default_val && !write_defaults) return 1;
    ok = tg3__json_set_bool(o, key, val != 0);
    return ok;
}

static int tg3__json_from_double_array(const double *arr, uint32_t count, tg3json_value *out) {
    uint32_t i;
    int ok;
    tg3json_value_init_array(out);
    for (i = 0; i < count; ++i) {
        ok = tg3__json_array_append_real(out, arr[i]);
        if (!ok) {
            tg3json_value_free(out);
            return 0;
        }
    }
    return 1;
}

static int tg3__json_from_int_array(const int32_t *arr, uint32_t count, tg3json_value *out) {
    uint32_t i;
    int ok;
    tg3json_value_init_array(out);
    for (i = 0; i < count; ++i) {
        ok = tg3__json_array_append_int(out, arr[i]);
        if (!ok) {
            tg3json_value_free(out);
            return 0;
        }
    }
    return 1;
}

static int tg3__json_from_string_array(const tg3_str *arr, uint32_t count, tg3json_value *out) {
    uint32_t i;
    int ok;
    tg3json_value tmp;
    tg3json_value_init_array(out);
    for (i = 0; i < count; ++i) {
        if (!arr[i].data) continue;
        ok = tg3json_value_init_string_n(&tmp, arr[i].data, arr[i].len);
        if (!ok) {
            tg3json_value_free(out);
            return 0;
        }
        ok = tg3__json_push_take(out, &tmp);
        if (!ok) {
            tg3json_value_free(out);
            return 0;
        }
    }
    return 1;
}

static int tg3__serialize_double_array(tg3json_value *o, const char *key,
                                       const double *arr, uint32_t count) {
    tg3json_value tmp;
    int ok;
    if (!arr || count == 0) return 1;
    ok = tg3__json_from_double_array(arr, count, &tmp);
    if (!ok) return 0;
    ok = tg3__json_set_take(o, key, &tmp);
    return ok;
}

static int tg3__serialize_int_array(tg3json_value *o, const char *key,
                                    const int32_t *arr, uint32_t count) {
    tg3json_value tmp;
    int ok;
    if (!arr || count == 0) return 1;
    ok = tg3__json_from_int_array(arr, count, &tmp);
    if (!ok) return 0;
    ok = tg3__json_set_take(o, key, &tmp);
    return ok;
}

static int tg3__serialize_ext_int_array(tg3json_value *o, const char *name, const char *key,
                                        const int32_t *arr, uint32_t count) {
    tg3json_value *ext;
    int ok;
    if (!arr || count == 0) return 1;
    ext = tg3__json_ensure_ext(o, name);
    if (!ext) return 0;
    ok = tg3__serialize_int_array(ext, key, arr, count);
    return ok;
}

static int tg3__serialize_string_array(tg3json_value *o, const char *key,
                                       const tg3_str *arr, uint32_t count) {
    tg3json_value tmp;
    int ok;
    if (!arr || count == 0) return 1;
    ok = tg3__json_from_string_array(arr, count, &tmp);
    if (!ok) return 0;
    ok = tg3__json_set_take(o, key, &tmp);
    return ok;
}

static int tg3__value_to_json(const tg3_value *v, tg3json_value *out) {
    uint32_t i;
    int ok;
    tg3json_value item;
    tg3json_value_init_null(out);
    if (!v) return 1;
    switch (v->type) {
        case TG3_VALUE_NULL:
            return 1;
        case TG3_VALUE_BOOL:
            tg3json_value_init_bool(out, v->bool_val != 0);
            return 1;
        case TG3_VALUE_INT:
            tg3json_value_init_int(out, v->int_val);
            return 1;
        case TG3_VALUE_REAL:
            tg3json_value_init_real(out, v->real_val);
            return 1;
        case TG3_VALUE_STRING:
            ok = tg3json_value_init_string_n(out,
                v->string_val.data ? v->string_val.data : "",
                v->string_val.data ? v->string_val.len : 0);
            return ok;
        case TG3_VALUE_ARRAY:
            tg3json_value_init_array(out);
            for (i = 0; i < v->array_count; ++i) {
                ok = tg3__value_to_json(&v->array_data[i], &item);
                if (!ok) {
                    tg3json_value_free(out);
                    return 0;
                }
                ok = tg3__json_push_take(out, &item);
                if (!ok) {
                    tg3json_value_free(out);
                    return 0;
                }
            }
            return 1;
        case TG3_VALUE_OBJECT:
            tg3json_value_init_object(out);
            for (i = 0; i < v->object_count; ++i) {
                ok = tg3__value_to_json(&v->object_data[i].value, &item);
                if (!ok) {
                    tg3json_value_free(out);
                    return 0;
                }
                ok = tg3json_object_set_take_n(out,
                                               v->object_data[i].key.data ? v->object_data[i].key.data : "",
                                               v->object_data[i].key.data ? v->object_data[i].key.len : 0,
                                               &item);
                if (!ok) {
                    tg3json_value_free(&item);
                    tg3json_value_free(out);
                    return 0;
                }
            }
            return 1;
        case TG3_VALUE_BINARY:
            /* Binary blobs cannot be represented as JSON; emit null. */
            return 1;
    }
    return 0; /* unreachable: all enum cases handled above. */
}

static int tg3__serialize_extras_ext(tg3json_value *o, const tg3_extras_ext *ee) {
    uint32_t i;
    int ok;
    tg3json_value extras;
    tg3json_value item;
    if (!ee) return 1;
    if (ee->extras) {
        ok = tg3__value_to_json(ee->extras, &extras);
        if (!ok) return 0;
        ok = tg3__json_set_take(o, "extras", &extras);
        if (!ok) return 0;
    }
    if (ee->extensions && ee->extensions_count > 0) {
        tg3json_value *exts;
        exts = tg3__json_ensure_object(o, "extensions");
        if (!exts) return 0;
        for (i = 0; i < ee->extensions_count; ++i) {
            ok = tg3__value_to_json(&ee->extensions[i].value, &item);
            if (!ok) return 0;
            ok = tg3json_object_set_take_n(exts,
                                           ee->extensions[i].name.data ? ee->extensions[i].name.data : "",
                                           ee->extensions[i].name.data ? ee->extensions[i].name.len : 0,
                                           &item);
            if (!ok) {
                tg3json_value_free(&item);
                return 0;
            }
        }
    }
    if (ee->id.data && ee->id.len > 0) {
        ok = tg3__json_set_string_n(o, "id", ee->id.data, ee->id.len);
        if (!ok) return 0;
    }
    return 1;
}

static int tg3__serialize_texture_info(tg3json_value *parent, const char *key,
                                       const tg3_texture_info *ti, int wd) {
    tg3json_value o;
    int ok;
    if (ti->index < 0) return 1;
    tg3json_value_init_object(&o);
    ok = tg3__json_set_int(&o, "index", ti->index);
    if (ok) ok = tg3__serialize_int(&o, "texCoord", ti->tex_coord, 0, wd);
    if (ok) ok = tg3__serialize_extras_ext(&o, &ti->ext);
    if (ok) ok = tg3__json_set_take(parent, key, &o);
    if (!ok) {
        tg3json_value_free(&o);
        return 0;
    }
    return 1;
}

static int tg3__serialize_normal_texture_info(tg3json_value *parent, const char *key,
                                              const tg3_normal_texture_info *ti, int wd) {
    tg3json_value o;
    int ok;
    if (ti->index < 0) return 1;
    tg3json_value_init_object(&o);
    ok = tg3__json_set_int(&o, "index", ti->index);
    if (ok) ok = tg3__serialize_int(&o, "texCoord", ti->tex_coord, 0, wd);
    if (ok) ok = tg3__serialize_double(&o, "scale", ti->scale, 1.0, wd);
    if (ok) ok = tg3__serialize_extras_ext(&o, &ti->ext);
    if (ok) ok = tg3__json_set_take(parent, key, &o);
    if (!ok) {
        tg3json_value_free(&o);
        return 0;
    }
    return 1;
}

static int tg3__serialize_occlusion_texture_info(tg3json_value *parent, const char *key,
                                                 const tg3_occlusion_texture_info *ti, int wd) {
    tg3json_value o;
    int ok;
    if (ti->index < 0) return 1;
    tg3json_value_init_object(&o);
    ok = tg3__json_set_int(&o, "index", ti->index);
    if (ok) ok = tg3__serialize_int(&o, "texCoord", ti->tex_coord, 0, wd);
    if (ok) ok = tg3__serialize_double(&o, "strength", ti->strength, 1.0, wd);
    if (ok) ok = tg3__serialize_extras_ext(&o, &ti->ext);
    if (ok) ok = tg3__json_set_take(parent, key, &o);
    if (!ok) {
        tg3json_value_free(&o);
        return 0;
    }
    return 1;
}

static int tg3__serialize_asset(const tg3_asset *a, int wd, tg3json_value *out) {
    int ok;
    (void)wd;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "version", a->version);
    if (ok) ok = tg3__serialize_str(out, "generator", a->generator);
    if (ok) ok = tg3__serialize_str(out, "minVersion", a->min_version);
    if (ok) ok = tg3__serialize_str(out, "copyright", a->copyright);
    if (ok) ok = tg3__serialize_extras_ext(out, &a->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

#define TG3__BUFFER_URI_PREFIX "data:application/octet-stream;base64,"
/* The encoded payload and the complete data URI have separate lifetimes.
 * Copy the encoder's terminator along with its payload. */
static char *tg3__make_buffer_uri(const uint8_t *data, size_t n, size_t enc_len) {
    const char *prefix = TG3__BUFFER_URI_PREFIX;
    size_t prefix_len = sizeof(TG3__BUFFER_URI_PREFIX) - 1u;
    char *encoded;
    char *uri;
    encoded = tg3__b64_encode(data, n, NULL);
    if (!encoded) return NULL;
    uri = (char *)tg3__sys_alloc(prefix_len + enc_len + 1u);
    if (uri) {
        TINYGLTF3_MEMCPY(uri, prefix, prefix_len);
        TINYGLTF3_MEMCPY(&uri[prefix_len], encoded, enc_len + 1u);
    }
    tg3__sys_free(encoded);
    return uri;
}

static int tg3__serialize_embedded_uri(tg3json_value *out, const uint8_t *data, size_t n) {
    size_t enc_len = ((n + 2u) / 3u) * 4u;
    size_t prefix_len = sizeof(TG3__BUFFER_URI_PREFIX) - 1u;
    char *uri;
    int ok;
    uri = tg3__make_buffer_uri(data, n, enc_len);
    if (!uri) return 0;
    ok = tg3__json_set_string_n(out, "uri", uri, prefix_len + enc_len);
    tg3__sys_free(uri);
    return ok;
}

#undef TG3__BUFFER_URI_PREFIX

static int tg3__serialize_buffer(const tg3_buffer *b, int wd, int embed, tg3json_value *out) {
    int ok;
    (void)wd;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", b->name);
    if (ok) ok = tg3__json_set_int(out, "byteLength",
                                    (int64_t)(b->byte_length ? b->byte_length : b->data.count));
    if (ok) {
        if (b->uri.data && b->uri.len > 0) {
            ok = tg3__serialize_str(out, "uri", b->uri);
        } else if (embed && b->data.data && b->data.count > 0) {
            ok = tg3__serialize_embedded_uri(out, b->data.data, (size_t)b->data.count);
        }
    }
    if (ok) ok = tg3__serialize_extras_ext(out, &b->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_buffer_view(const tg3_buffer_view *bv, int wd, tg3json_value *out) {
    int ok;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", bv->name);
    if (ok) ok = tg3__json_set_int(out, "buffer", bv->buffer);
    if (ok) ok = tg3__json_set_int(out, "byteLength", (int64_t)bv->byte_length);
    if (ok) ok = tg3__serialize_uint64(out, "byteOffset", bv->byte_offset, 0, wd);
    if (ok && bv->byte_stride > 0) ok = tg3__json_set_int(out, "byteStride", bv->byte_stride);
    if (ok) ok = tg3__serialize_int(out, "target", bv->target, 0, wd);
    if (ok) ok = tg3__serialize_extras_ext(out, &bv->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_sparse_indices(const tg3_accessor *acc, int wd, tg3json_value *out) {
    int ok;
    tg3json_value_init_object(out);
    ok = tg3__json_set_int(out, "bufferView", acc->sparse.indices.buffer_view);
    if (ok) ok = tg3__json_set_int(out, "componentType", acc->sparse.indices.component_type);
    if (ok) ok = tg3__serialize_uint64(out, "byteOffset", acc->sparse.indices.byte_offset, 0, wd);
    if (ok) ok = tg3__serialize_extras_ext(out, &acc->sparse.indices.ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_sparse_values(const tg3_accessor *acc, int wd, tg3json_value *out) {
    int ok;
    tg3json_value_init_object(out);
    ok = tg3__json_set_int(out, "bufferView", acc->sparse.values.buffer_view);
    if (ok) ok = tg3__serialize_uint64(out, "byteOffset", acc->sparse.values.byte_offset, 0, wd);
    if (ok) ok = tg3__serialize_extras_ext(out, &acc->sparse.values.ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_sparse(const tg3_accessor *acc, int wd, tg3json_value *out) {
    int ok;
    tg3json_value item;
    tg3json_value_init_object(out);
    ok = tg3__json_set_int(out, "count", acc->sparse.count);
    if (ok) ok = tg3__serialize_sparse_indices(acc, wd, &item);
    if (ok) ok = tg3__json_set_take(out, "indices", &item);
    if (ok) ok = tg3__serialize_sparse_values(acc, wd, &item);
    if (ok) ok = tg3__json_set_take(out, "values", &item);
    if (ok) ok = tg3__serialize_extras_ext(out, &acc->sparse.ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_accessor(const tg3_accessor *acc, int wd, tg3json_value *out) {
    int ok;
    tg3json_value sparse;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", acc->name);
    if (ok) ok = tg3__serialize_uint64(out, "byteOffset", acc->byte_offset, 0, wd);
    if (ok) ok = tg3__json_set_int(out, "componentType", acc->component_type);
    if (ok) ok = tg3__json_set_int(out, "count", (int64_t)acc->count);
    if (ok) ok = tg3__json_set_string(out, "type", tg3__accessor_type_to_string(acc->type));
    if (ok) ok = tg3__serialize_bool(out, "normalized", acc->normalized, 0, wd);
    if (ok) ok = tg3__serialize_double_array(out, "min", acc->min_values, acc->min_values_count);
    if (ok) ok = tg3__serialize_double_array(out, "max", acc->max_values, acc->max_values_count);
    if (ok && acc->buffer_view >= 0) ok = tg3__json_set_int(out, "bufferView", acc->buffer_view);
    if (ok && acc->sparse.is_sparse) {
        ok = tg3__serialize_sparse(acc, wd, &sparse);
        if (ok) ok = tg3__json_set_take(out, "sparse", &sparse);
    }
    if (ok) ok = tg3__serialize_extras_ext(out, &acc->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_image(const tg3_image *img, int wd, int embed, tg3json_value *out) {
    int ok;
    (void)wd;
    (void)embed;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", img->name);
    if (ok) ok = tg3__serialize_str(out, "uri", img->uri);
    if (ok) ok = tg3__serialize_str(out, "mimeType", img->mime_type);
    if (ok) ok = tg3__serialize_extras_ext(out, &img->ext);
    if (ok && img->buffer_view >= 0) ok = tg3__json_set_int(out, "bufferView", img->buffer_view);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_sampler(const tg3_sampler *s, int wd, tg3json_value *out) {
    int ok;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", s->name);
    if (ok) ok = tg3__serialize_int(out, "wrapS", s->wrap_s, TG3_TEXTURE_WRAP_REPEAT, wd);
    if (ok) ok = tg3__serialize_int(out, "wrapT", s->wrap_t, TG3_TEXTURE_WRAP_REPEAT, wd);
    if (ok) ok = tg3__serialize_extras_ext(out, &s->ext);
    if (ok && s->min_filter >= 0) ok = tg3__json_set_int(out, "minFilter", s->min_filter);
    if (ok && s->mag_filter >= 0) ok = tg3__json_set_int(out, "magFilter", s->mag_filter);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_texture(const tg3_texture *t, int wd, tg3json_value *out) {
    int ok;
    (void)wd;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", t->name);
    if (ok) ok = tg3__serialize_extras_ext(out, &t->ext);
    if (ok && t->sampler >= 0) ok = tg3__json_set_int(out, "sampler", t->sampler);
    if (ok && t->source >= 0) ok = tg3__json_set_int(out, "source", t->source);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_pbr(const tg3_pbr_metallic_roughness *p, int wd, tg3json_value *out) {
    int ok;
    tg3json_value_init_object(out);
    ok = 1;
    if (ok && (p->base_color_factor[0] != 1.0 || p->base_color_factor[1] != 1.0 ||
               p->base_color_factor[2] != 1.0 || p->base_color_factor[3] != 1.0 || wd))
        ok = tg3__serialize_double_array(out, "baseColorFactor", p->base_color_factor, 4);
    if (ok) ok = tg3__serialize_double(out, "metallicFactor", p->metallic_factor, 1.0, wd);
    if (ok) ok = tg3__serialize_double(out, "roughnessFactor", p->roughness_factor, 1.0, wd);
    if (ok) ok = tg3__serialize_texture_info(out, "baseColorTexture", &p->base_color_texture, wd);
    if (ok)
        ok = tg3__serialize_texture_info(out, "metallicRoughnessTexture", &p->metallic_roughness_texture, wd);
    if (ok) ok = tg3__serialize_extras_ext(out, &p->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_material(const tg3_material *m, int wd, tg3json_value *out) {
    int ok;
    tg3json_value item;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", m->name);
    if (ok) ok = tg3__serialize_pbr(&m->pbr_metallic_roughness, wd, &item);
    if (ok && tg3json_object_size(&item) > 0) ok = tg3__json_set_take(out, "pbrMetallicRoughness", &item);
    if (ok) ok = tg3__serialize_normal_texture_info(out, "normalTexture", &m->normal_texture, wd);
    if (ok) ok = tg3__serialize_occlusion_texture_info(out, "occlusionTexture", &m->occlusion_texture, wd);
    if (ok) ok = tg3__serialize_texture_info(out, "emissiveTexture", &m->emissive_texture, wd);
    if (ok && (m->emissive_factor[0] != 0.0 || m->emissive_factor[1] != 0.0 || m->emissive_factor[2] != 0.0 || wd))
        ok = tg3__serialize_double_array(out, "emissiveFactor", m->emissive_factor, 3);
    if (ok && m->alpha_mode.data && !tg3__str_eq_cstr(&m->alpha_mode, "OPAQUE"))
        ok = tg3__serialize_str(out, "alphaMode", m->alpha_mode);
    if (ok) ok = tg3__serialize_double(out, "alphaCutoff", m->alpha_cutoff, 0.5, wd);
    if (ok) ok = tg3__serialize_bool(out, "doubleSided", m->double_sided, 0, wd);
    if (ok) ok = tg3__serialize_extras_ext(out, &m->ext);
    if (ok) ok = tg3__serialize_ext_int_array(out, "MSFT_lod", "ids", m->lods, m->lods_count);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_attributes(const tg3_str_int_pair *pairs, uint32_t count,
                                     tg3json_value *out) {
    tg3json_value item;
    uint32_t i;
    int ok;
    tg3json_value_init_object(out);
    for (i = 0; i < count; ++i) {
        tg3json_value_init_int(&item, pairs[i].value);
        ok = tg3json_object_set_take_n(out, pairs[i].key.data ? pairs[i].key.data : "",
                                       pairs[i].key.data ? pairs[i].key.len : 0, &item);
        if (!ok) {
            tg3json_value_free(&item);
            tg3json_value_free(out);
            return 0;
        }
    }
    return 1;
}

static int tg3__serialize_targets(const tg3_primitive *p, tg3json_value *out) {
    tg3json_value item;
    uint32_t i;
    int ok;
    tg3json_value_init_array(out);
    for (i = 0; i < p->targets_count; ++i) {
        ok = tg3__serialize_attributes(p->targets[i],
                                       p->target_attribute_counts ? p->target_attribute_counts[i] : 0, &item);
        if (ok) ok = tg3__json_push_take(out, &item);
        if (!ok) {
            tg3json_value_free(out);
            return 0;
        }
    }
    return 1;
}

static int tg3__serialize_primitive(const tg3_primitive *p, int wd, tg3json_value *out) {
    int ok;
    tg3json_value item;
    tg3json_value_init_object(out);
    ok = 1;
    if (p->attributes && p->attributes_count > 0) {
        ok = tg3__serialize_attributes(p->attributes, p->attributes_count, &item);
        if (ok) ok = tg3__json_set_take(out, "attributes", &item);
    }
    if (ok && p->indices >= 0) ok = tg3__json_set_int(out, "indices", p->indices);
    if (ok && p->material >= 0) ok = tg3__json_set_int(out, "material", p->material);
    if (ok) ok = tg3__serialize_int(out, "mode", p->mode, TG3_MODE_TRIANGLES, wd);
    if (ok && p->targets && p->targets_count > 0) {
        ok = tg3__serialize_targets(p, &item);
        if (ok) ok = tg3__json_set_take(out, "targets", &item);
    }
    if (ok) ok = tg3__serialize_extras_ext(out, &p->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_primitives(tg3json_value *out, const tg3_primitive *items,
                                    uint32_t count, int wd) {
    tg3json_value arr, item;
    uint32_t i;
    int ok;
    if (!items || count == 0) return 1;
    tg3json_value_init_array(&arr);
    for (i = 0; i < count; ++i) {
        ok = tg3__serialize_primitive(&items[i], wd, &item);
        if (ok) ok = tg3__json_push_take(&arr, &item);
        if (!ok) {
            tg3json_value_free(&arr);
            return 0;
        }
    }
    ok = tg3__json_set_take(out, "primitives", &arr);
    return ok;
}

static int tg3__serialize_mesh(const tg3_mesh *m, int wd, tg3json_value *out) {
    int ok;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", m->name);
    if (ok) ok = tg3__serialize_primitives(out, m->primitives, m->primitives_count, wd);
    if (ok) ok = tg3__serialize_double_array(out, "weights", m->weights, m->weights_count);
    if (ok) ok = tg3__serialize_extras_ext(out, &m->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_node(const tg3_node *n, int wd, tg3json_value *out) {
    int ok;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", n->name);
    if (ok) ok = tg3__serialize_int_array(out, "children", n->children, n->children_count);
    if (ok && n->camera >= 0) ok = tg3__json_set_int(out, "camera", n->camera);
    if (ok && n->skin >= 0) ok = tg3__json_set_int(out, "skin", n->skin);
    if (ok && n->mesh >= 0) ok = tg3__json_set_int(out, "mesh", n->mesh);
    if (ok && n->has_matrix) ok = tg3__serialize_double_array(out, "matrix", n->matrix, 16);
    if (ok && !n->has_matrix && (n->translation[0] != 0.0 || n->translation[1] != 0.0 ||
               n->translation[2] != 0.0 || wd))
        ok = tg3__serialize_double_array(out, "translation", n->translation, 3);
    if (ok && !n->has_matrix && (n->rotation[0] != 0.0 || n->rotation[1] != 0.0 ||
               n->rotation[2] != 0.0 || n->rotation[3] != 1.0 || wd))
        ok = tg3__serialize_double_array(out, "rotation", n->rotation, 4);
    if (ok && !n->has_matrix && (n->scale[0] != 1.0 || n->scale[1] != 1.0 || n->scale[2] != 1.0 || wd))
        ok = tg3__serialize_double_array(out, "scale", n->scale, 3);
    if (ok) ok = tg3__serialize_double_array(out, "weights", n->weights, n->weights_count);
    if (ok) ok = tg3__serialize_extras_ext(out, &n->ext);
    if (ok) ok = tg3__serialize_ext_int(out, "KHR_lights_punctual", "light", n->light);
    if (ok) ok = tg3__serialize_ext_int(out, "KHR_audio", "emitter", n->emitter);
    if (ok) ok = tg3__serialize_ext_int_array(out, "MSFT_lod", "ids", n->lods, n->lods_count);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

/* A skin always has a joints array, even when the source is empty. */
static int tg3__serialize_joints(const tg3_skin *s, int wd, tg3json_value *out) {
    int ok;
    (void)wd;
    if (!s->joints) {
        tg3json_value_init_array(out);
        return 1;
    }
    ok = tg3__json_from_int_array(s->joints, s->joints_count, out);
    return ok;
}

static int tg3__serialize_skin(const tg3_skin *s, int wd, tg3json_value *out) {
    int ok;
    tg3json_value joints;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", s->name);
    if (ok) ok = tg3__serialize_joints(s, wd, &joints);
    if (ok) ok = tg3__json_set_take(out, "joints", &joints);
    if (ok) ok = tg3__serialize_extras_ext(out, &s->ext);
    if (ok && s->inverse_bind_matrices >= 0)
        ok = tg3__json_set_int(out, "inverseBindMatrices", s->inverse_bind_matrices);
    if (ok && s->skeleton >= 0) ok = tg3__json_set_int(out, "skeleton", s->skeleton);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_channel_target(const tg3_animation_channel *c, int wd, tg3json_value *out) {
    int ok;
    (void)wd;
    tg3json_value_init_object(out);
    ok = 1;
    if (ok && c->target.node >= 0) ok = tg3__json_set_int(out, "node", c->target.node);
    if (ok) ok = tg3__serialize_req_str(out, "path", c->target.path);
    if (ok) ok = tg3__serialize_extras_ext(out, &c->target.ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_channel(const tg3_animation_channel *c, int wd, tg3json_value *out) {
    int ok;
    tg3json_value target;
    tg3json_value_init_object(out);
    ok = tg3__json_set_int(out, "sampler", c->sampler);
    if (ok) ok = tg3__serialize_channel_target(c, wd, &target);
    if (ok) ok = tg3__json_set_take(out, "target", &target);
    if (ok) ok = tg3__serialize_extras_ext(out, &c->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_anim_sampler(const tg3_animation_sampler *s, int wd, tg3json_value *out) {
    int ok;
    (void)wd;
    tg3json_value_init_object(out);
    ok = tg3__json_set_int(out, "input", s->input);
    if (ok) ok = tg3__json_set_int(out, "output", s->output);
    if (ok) ok = tg3__serialize_str(out, "interpolation", s->interpolation);
    if (ok) ok = tg3__serialize_extras_ext(out, &s->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_channels(tg3json_value *out, const tg3_animation_channel *items,
                                    uint32_t count, int wd) {
    tg3json_value arr, item;
    uint32_t i;
    int ok;
    if (!items || count == 0) return 1;
    tg3json_value_init_array(&arr);
    for (i = 0; i < count; ++i) {
        ok = tg3__serialize_channel(&items[i], wd, &item);
        if (ok) ok = tg3__json_push_take(&arr, &item);
        if (!ok) {
            tg3json_value_free(&arr);
            return 0;
        }
    }
    ok = tg3__json_set_take(out, "channels", &arr);
    return ok;
}

static int tg3__serialize_anim_samplers(tg3json_value *out, const tg3_animation_sampler *items,
                                    uint32_t count, int wd) {
    tg3json_value arr, item;
    uint32_t i;
    int ok;
    if (!items || count == 0) return 1;
    tg3json_value_init_array(&arr);
    for (i = 0; i < count; ++i) {
        ok = tg3__serialize_anim_sampler(&items[i], wd, &item);
        if (ok) ok = tg3__json_push_take(&arr, &item);
        if (!ok) {
            tg3json_value_free(&arr);
            return 0;
        }
    }
    ok = tg3__json_set_take(out, "samplers", &arr);
    return ok;
}

static int tg3__serialize_animation(const tg3_animation *a, int wd, tg3json_value *out) {
    int ok;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", a->name);
    if (ok) ok = tg3__serialize_channels(out, a->channels, a->channels_count, wd);
    if (ok) ok = tg3__serialize_anim_samplers(out, a->samplers, a->samplers_count, wd);
    if (ok) ok = tg3__serialize_extras_ext(out, &a->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_perspective(const tg3_camera *c, int wd, tg3json_value *out) {
    int ok;
    (void)wd;
    tg3json_value_init_object(out);
    ok = 1;
    if (ok && c->perspective.aspect_ratio > 0.0)
        ok = tg3__json_set_real(out, "aspectRatio", c->perspective.aspect_ratio);
    if (ok) ok = tg3__json_set_real(out, "yfov", c->perspective.yfov);
    if (ok && c->perspective.zfar > 0.0) ok = tg3__json_set_real(out, "zfar", c->perspective.zfar);
    if (ok) ok = tg3__json_set_real(out, "znear", c->perspective.znear);
    if (ok) ok = tg3__serialize_extras_ext(out, &c->perspective.ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_orthographic(const tg3_camera *c, int wd, tg3json_value *out) {
    int ok;
    (void)wd;
    tg3json_value_init_object(out);
    ok = tg3__json_set_real(out, "xmag", c->orthographic.xmag);
    if (ok) ok = tg3__json_set_real(out, "ymag", c->orthographic.ymag);
    if (ok) ok = tg3__json_set_real(out, "zfar", c->orthographic.zfar);
    if (ok) ok = tg3__json_set_real(out, "znear", c->orthographic.znear);
    if (ok) ok = tg3__serialize_extras_ext(out, &c->orthographic.ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_camera(const tg3_camera *c, int wd, tg3json_value *out) {
    int ok;
    tg3json_value item;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", c->name);
    if (ok) ok = tg3__serialize_req_str(out, "type", c->type);
    if (ok && c->type.data && tg3__str_eq_cstr(&c->type, "perspective")) {
        ok = tg3__serialize_perspective(c, wd, &item);
        if (ok) ok = tg3__json_set_take(out, "perspective", &item);
    } else if (ok && c->type.data && tg3__str_eq_cstr(&c->type, "orthographic")) {
        ok = tg3__serialize_orthographic(c, wd, &item);
        if (ok) ok = tg3__json_set_take(out, "orthographic", &item);
    }
    if (ok) ok = tg3__serialize_extras_ext(out, &c->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_scene(const tg3_scene *s, int wd, tg3json_value *out) {
    int ok;
    (void)wd;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", s->name);
    if (ok) ok = tg3__serialize_int_array(out, "nodes", s->nodes, s->nodes_count);
    if (ok) ok = tg3__serialize_extras_ext(out, &s->ext);
    if (ok)
        ok = tg3__serialize_ext_int_array(out, "KHR_audio", "emitters", s->audio_emitters, s->audio_emitters_count);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_spot(const tg3_light *l, int wd, tg3json_value *out) {
    int ok;
    tg3json_value_init_object(out);
    ok = tg3__serialize_double(out, "innerConeAngle", l->spot.inner_cone_angle, 0.0, wd);
    if (ok) ok = tg3__serialize_double(out, "outerConeAngle", l->spot.outer_cone_angle, 0.7853981634, wd);
    if (ok) ok = tg3__serialize_extras_ext(out, &l->spot.ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_light(const tg3_light *l, int wd, tg3json_value *out) {
    int ok;
    tg3json_value item;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", l->name);
    if (ok) ok = tg3__serialize_req_str(out, "type", l->type);
    if (ok) ok = tg3__serialize_double(out, "intensity", l->intensity, 1.0, wd);
    if (ok) ok = tg3__serialize_double(out, "range", l->range, 0.0, wd);
    if (ok && (l->color[0] != 1.0 || l->color[1] != 1.0 || l->color[2] != 1.0 || wd))
        ok = tg3__serialize_double_array(out, "color", l->color, 3);
    if (ok && l->type.data && tg3__str_eq_cstr(&l->type, "spot")) {
        ok = tg3__serialize_spot(l, wd, &item);
        if (ok) ok = tg3__json_set_take(out, "spot", &item);
    }
    if (ok) ok = tg3__serialize_extras_ext(out, &l->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_audio_source(const tg3_audio_source *a, int wd, tg3json_value *out) {
    int ok;
    (void)wd;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", a->name);
    if (ok) ok = tg3__serialize_str(out, "uri", a->uri);
    if (ok && a->buffer_view >= 0) ok = tg3__json_set_int(out, "bufferView", a->buffer_view);
    if (ok) ok = tg3__serialize_str(out, "mimeType", a->mime_type);
    if (ok) ok = tg3__serialize_extras_ext(out, &a->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_positional(const tg3_positional_emitter *p, int wd, tg3json_value *out) {
    int ok;
    tg3json_value_init_object(out);
    ok = tg3__serialize_double(out, "coneInnerAngle", p->cone_inner_angle, 6.283185307179586, wd);
    if (ok) ok = tg3__serialize_double(out, "coneOuterAngle", p->cone_outer_angle, 6.283185307179586, wd);
    if (ok) ok = tg3__serialize_double(out, "coneOuterGain", p->cone_outer_gain, 0.0, wd);
    if (ok) ok = tg3__serialize_double(out, "maxDistance", p->max_distance, 100.0, wd);
    if (ok) ok = tg3__serialize_double(out, "refDistance", p->ref_distance, 1.0, wd);
    if (ok) ok = tg3__serialize_double(out, "rolloffFactor", p->rolloff_factor, 1.0, wd);
    if (ok) ok = tg3__serialize_extras_ext(out, &p->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_audio_emitter(const tg3_audio_emitter *e, int wd, tg3json_value *out) {
    int ok;
    tg3json_value item;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "name", e->name);
    if (ok) ok = tg3__serialize_double(out, "gain", e->gain, 1.0, wd);
    if (ok) ok = tg3__serialize_bool(out, "loop", e->loop, 0, wd);
    if (ok) ok = tg3__serialize_bool(out, "playing", e->playing, 0, wd);
    if (ok) ok = tg3__serialize_str(out, "type", e->type);
    if (ok) ok = tg3__serialize_str(out, "distanceModel", e->distance_model);
    if (ok && e->source >= 0) ok = tg3__json_set_int(out, "source", e->source);
    if (ok) ok = tg3__serialize_positional(&e->positional, wd, &item);
    if (ok && tg3json_object_size(&item) > 0) ok = tg3__json_set_take(out, "positional", &item);
    if (ok) ok = tg3__serialize_extras_ext(out, &e->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_file(const tg3_file *f, int wd, tg3json_value *out) {
    int ok;
    (void)wd;
    tg3json_value_init_object(out);
    ok = tg3__serialize_str(out, "uri", f->uri);
    if (ok) ok = tg3__serialize_str(out, "mimeType", f->mime_type);
    if (ok) ok = tg3__serialize_extras_ext(out, &f->ext);
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

static int tg3__serialize_model(const tg3_model *model, int wd,
                                int embed_images, int embed_buffers,
                                tg3json_value *out) {
    int ok;
    tg3json_value asset, arr, item, *ext;
    uint32_t i;
    tg3json_value_init_object(out);
    ok = tg3__serialize_asset(&model->asset, wd, &asset);
    if (ok) ok = tg3__json_set_take(out, "asset", &asset);
    if (ok && model->default_scene >= 0) ok = tg3__json_set_int(out, "scene", model->default_scene);
    if (ok)
        ok = tg3__serialize_string_array(out, "extensionsUsed", model->extensions_used, model->extensions_used_count);
    if (ok)
        ok = tg3__serialize_string_array(out, "extensionsRequired", model->extensions_required, model->extensions_required_count);
    if (ok) ok = tg3__serialize_int_array(out, "thumbnails", model->thumbnails, model->thumbnails_count);

/* Each record writer releases a partial item on failure. The take helpers
 * consume their argument on both paths. Only an unfinished array remains. */
#define TG3__SERIALIZE_ARRAY_INTO(obj, json_key, arr_ptr, arr_count, fn, ...) \
    do { \
        if (ok && (arr_ptr) && (arr_count) > 0) { \
            tg3json_value_init_array(&arr); \
            for (i = 0; i < (arr_count); ++i) { \
                ok = fn(&(arr_ptr)[i], __VA_ARGS__, &item); \
                if (ok) ok = tg3__json_push_take(&arr, &item); \
                if (!ok) break; \
            } \
            if (ok) ok = tg3__json_set_take(obj, json_key, &arr); \
            else tg3json_value_free(&arr); \
        } \
    } while (0)

#define TG3__SERIALIZE_ARRAY_FIELD(json_key, arr_ptr, arr_count, fn, ...) \
    TG3__SERIALIZE_ARRAY_INTO(out, json_key, arr_ptr, arr_count, fn, __VA_ARGS__)

    TG3__SERIALIZE_ARRAY_FIELD("buffers", model->buffers, model->buffers_count, tg3__serialize_buffer, wd, embed_buffers);
    TG3__SERIALIZE_ARRAY_FIELD("bufferViews", model->buffer_views, model->buffer_views_count, tg3__serialize_buffer_view, wd);
    TG3__SERIALIZE_ARRAY_FIELD("accessors", model->accessors, model->accessors_count, tg3__serialize_accessor, wd);
    TG3__SERIALIZE_ARRAY_FIELD("meshes", model->meshes, model->meshes_count, tg3__serialize_mesh, wd);
    TG3__SERIALIZE_ARRAY_FIELD("nodes", model->nodes, model->nodes_count, tg3__serialize_node, wd);
    TG3__SERIALIZE_ARRAY_FIELD("materials", model->materials, model->materials_count, tg3__serialize_material, wd);
    TG3__SERIALIZE_ARRAY_FIELD("textures", model->textures, model->textures_count, tg3__serialize_texture, wd);
    TG3__SERIALIZE_ARRAY_FIELD("samplers", model->samplers, model->samplers_count, tg3__serialize_sampler, wd);
    TG3__SERIALIZE_ARRAY_FIELD("images", model->images, model->images_count, tg3__serialize_image, wd, embed_images);
    TG3__SERIALIZE_ARRAY_FIELD("skins", model->skins, model->skins_count, tg3__serialize_skin, wd);
    TG3__SERIALIZE_ARRAY_FIELD("animations", model->animations, model->animations_count, tg3__serialize_animation, wd);
    TG3__SERIALIZE_ARRAY_FIELD("cameras", model->cameras, model->cameras_count, tg3__serialize_camera, wd);
    TG3__SERIALIZE_ARRAY_FIELD("scenes", model->scenes, model->scenes_count, tg3__serialize_scene, wd);
    TG3__SERIALIZE_ARRAY_FIELD("files", model->files, model->files_count, tg3__serialize_file, wd);

    if (ok) ok = tg3__serialize_extras_ext(out, &model->ext);

    /* Sections inside extensions. A parsed model has their source text in
     * model->ext, with members that the structs do not have, so that is kept. */
#define TG3__SERIALIZE_EXT_FIELD(ext_name, json_key, arr_ptr, arr_count, fn) \
    do { \
        if (ok && (arr_ptr) && (arr_count) > 0) { \
            ext = tg3__json_ensure_ext(out, ext_name); \
            if (!ext) ok = 0; \
            else if (!tg3json_object_get(ext, json_key)) \
                TG3__SERIALIZE_ARRAY_INTO(ext, json_key, arr_ptr, arr_count, fn, wd); \
        } \
    } while (0)

    TG3__SERIALIZE_EXT_FIELD("KHR_lights_punctual", "lights", model->lights, model->lights_count, tg3__serialize_light);
    TG3__SERIALIZE_EXT_FIELD("KHR_audio", "sources", model->audio_sources, model->audio_sources_count, tg3__serialize_audio_source);
    TG3__SERIALIZE_EXT_FIELD("KHR_audio", "emitters", model->audio_emitters, model->audio_emitters_count, tg3__serialize_audio_emitter);

#undef TG3__SERIALIZE_EXT_FIELD
#undef TG3__SERIALIZE_ARRAY_FIELD
#undef TG3__SERIALIZE_ARRAY_INTO
    if (!ok) {
        tg3json_value_free(out);
        return 0;
    }
    return 1;
}

/* JSON has no NaN/Infinity literal: the stringifier would emit `null`, which
 * silently corrupts model fields (e.g. alphaCutoff). Detect non-finite reals in
 * the serialized tree and refuse to write instead. */
static int tg3__json_tree_has_nonfinite(const tg3json_value *v) {
    size_t i;
    if (!v) return 0;
    switch (v->type) {
        case TG3JSON_REAL:
            return !tg3__isfinite(v->u.real);
        case TG3JSON_ARRAY:
            for (i = 0; i < v->u.array.count; ++i) {
                if (tg3__json_tree_has_nonfinite(&v->u.array.items[i])) return 1;
            }
            return 0;
        case TG3JSON_OBJECT:
            for (i = 0; i < v->u.object.count; ++i) {
                if (tg3__json_tree_has_nonfinite(v->u.object.items[i].value)) return 1;
            }
            return 0;
        case TG3JSON_NULL:
        case TG3JSON_BOOL:
        case TG3JSON_INT:
        case TG3JSON_STRING:
            return 0;
    }
    return 0;
}

TINYGLTF3_API tg3_error_code tg3_write_to_memory(const tg3_model *model, tg3_error_stack *errors,
                                                 uint8_t **out_data, uint64_t *out_size,
                                                 const tg3_write_options *options) {
    tg3_write_options default_opts;
    tg3json_value root;
    char *json_str;
    /* Addressable slots for the lengths written by the two helpers. */
    size_t json_size[1];
    size_t json_len;
    int ok;
    if (out_data) *out_data = NULL;
    if (out_size) *out_size = 0;
    if (!model || !out_data || !out_size) return TG3_ERR_WRITE_FAILED;
    if (!options) {
        tg3_write_options_init(&default_opts);
        options = &default_opts;
    }
    ok = tg3__serialize_model(model, options->serialize_defaults,
                              options->embed_images, options->embed_buffers, &root);
    if (!ok) {
        tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_OUT_OF_MEMORY,
                        "Failed to serialize model to JSON tree", NULL, -1);
        return TG3_ERR_OUT_OF_MEMORY;
    }
    if (tg3__json_tree_has_nonfinite(&root)) {
        tg3json_value_free(&root);
        tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_SERIALIZE_FAILED,
                        "Model contains a NaN or infinite number, which JSON cannot represent",
                        NULL, -1);
        return TG3_ERR_SERIALIZE_FAILED;
    }
    if (options->pretty_print) json_str = tg3json_stringify_pretty(&root, 2, json_size);
    else json_str = tg3json_stringify(&root, json_size);
    tg3json_value_free(&root);
    if (!json_str) {
        tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_OUT_OF_MEMORY,
                        "Failed to stringify JSON output", NULL, -1);
        return TG3_ERR_OUT_OF_MEMORY;
    }
    json_len = json_size[0];
    if (options->write_binary) {
        tg3__glb_frame f;
        uint64_t layout_size[1];
        uint64_t total;
        uint64_t i;
        const uint8_t *bin_data = NULL;
        uint64_t bin_len = 0;
        uint8_t *glb;
        if (model->buffers_count > 0 && model->buffers && model->buffers[0].data.data) {
            bin_data = model->buffers[0].data.data;
            bin_len = model->buffers[0].data.count;
        }
        layout_size[0] = 0;
        ok = tg3__glb_layout((uint64_t)json_len, bin_len, options->write_glb_64bit ? 1 : 0,
                             &f, layout_size);
        total = layout_size[0];
        if (!ok || (uint64_t)(size_t)total != total) {
            tg3__sys_free(json_str);
            tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_WRITE_FAILED,
                            options->write_glb_64bit
                                ? "GLB output size overflows"
                                : "GLB output exceeds 4 GiB (set write_glb_64bit for glTF 2.1 GLB)",
                            NULL, -1);
            return TG3_ERR_WRITE_FAILED;
        }
        glb = (uint8_t *)tg3__sys_alloc((size_t)total);
        if (!glb) {
            tg3__sys_free(json_str);
            tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_OUT_OF_MEMORY,
                            "OOM allocating GLB output", NULL, -1);
            return TG3_ERR_OUT_OF_MEMORY;
        }
        tg3__glb_write_headers(glb, &f, total);
        TINYGLTF3_MEMCPY(&glb[f.json_off], json_str, json_len);
        for (i = (uint64_t)json_len; i < f.json_len; ++i) glb[f.json_off + i] = ' ';
        if (f.has_bin) {
            TINYGLTF3_MEMCPY(&glb[f.bin_off], bin_data, (size_t)bin_len);
            for (i = bin_len; i < f.bin_len; ++i) glb[f.bin_off + i] = 0;
        }
        tg3__sys_free(json_str);
        *out_data = glb;
        *out_size = total;
        return TG3_OK;
    } else {
        uint8_t *data;
        data = (uint8_t *)tg3__sys_alloc(json_len);
        if (!data) {
            tg3__sys_free(json_str);
            tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_OUT_OF_MEMORY,
                            "OOM allocating JSON output", NULL, -1);
            return TG3_ERR_OUT_OF_MEMORY;
        }
        TINYGLTF3_MEMCPY(data, json_str, json_len);
        tg3__sys_free(json_str);
        *out_data = data;
        *out_size = (uint64_t)json_len;
        return TG3_OK;
    }
}

TINYGLTF3_API tg3_error_code tg3_write_to_file(const tg3_model *model, tg3_error_stack *errors,
                                               const char *filename, uint32_t filename_len,
                                               const tg3_write_options *options) {
    tg3_write_options opts;
    uint8_t *data = NULL;
    uint64_t size = 0;
    tg3_error_code err;
    int32_t ok;
    if (options) opts = *options;
    else tg3_write_options_init(&opts);
#if defined(TINYGLTF3_ENABLE_FS) && !defined(TINYGLTF3_NO_STDLIB)
    tg3__set_default_fs(&opts.fs);
#endif
    if (!opts.fs.write_file) {
        tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_FS_NOT_AVAILABLE,
                        "No filesystem write callback", NULL, -1);
        return TG3_ERR_FS_NOT_AVAILABLE;
    }
    err = tg3_write_to_memory(model, errors, &data, &size, &opts);
    if (err != TG3_OK) return err;
    ok = opts.fs.write_file(filename, filename_len, data, size, opts.fs.user_data);
    TINYGLTF3_FREE(data);
    if (!ok) {
        tg3__error_push(errors, TG3_SEVERITY_ERROR, TG3_ERR_FILE_WRITE,
                        "Failed to write file", NULL, -1);
        return TG3_ERR_FILE_WRITE;
    }
    return TG3_OK;
}

TINYGLTF3_API void tg3_write_free(uint8_t *data, const tg3_write_options *options) {
    (void)options;
    TINYGLTF3_FREE(data);
}

TINYGLTF3_API tg3_writer *tg3_writer_create(tg3_write_chunk_fn chunk_fn, void *user_data,
                                            const tg3_write_options *options) {
    tg3_writer *w = (tg3_writer *)TINYGLTF3_MALLOC(sizeof(tg3_writer));
    if (!w) return NULL;
    TINYGLTF3_MEMSET(w, 0, sizeof(*w));
    w->chunk_fn = chunk_fn;
    w->user_data = user_data;
    if (options) w->options = *options;
    else tg3_write_options_init(&w->options);
    tg3json_value_init_object(&w->root);
    return w;
}

TINYGLTF3_API tg3_error_code tg3_writer_begin(tg3_writer *w, const tg3_asset *asset) {
    tg3json_value asset_json;
    if (!w || !asset) return TG3_ERR_WRITE_FAILED;
    tg3json_value_init_null(&asset_json);
    if (!tg3__serialize_asset(asset, w->options.serialize_defaults, &asset_json) ||
        !tg3__json_set_take(&w->root, "asset", &asset_json)) {
        tg3json_value_free(&asset_json);
        return TG3_ERR_OUT_OF_MEMORY;
    }
    w->begun = 1;
    return TG3_OK;
}

static tg3_error_code tg3__writer_add_item(tg3_writer *w, const char *json_key, const tg3json_value *item) {
    tg3json_value *arr;
    if (!w || !w->begun) return TG3_ERR_WRITE_FAILED;
    arr = tg3__json_ensure_array(&w->root, json_key);
    if (!arr || !tg3json_array_append_copy(arr, item)) {
        return TG3_ERR_OUT_OF_MEMORY;
    }
    return TG3_OK;
}

#define TG3__WRITER_ADD_IMPL(name, Type, json_key, serialize_fn, ...) \
    TINYGLTF3_API tg3_error_code tg3_writer_add_##name(tg3_writer *w, const Type *item) { \
        tg3json_value tmp; \
        if (!item) return TG3_ERR_WRITE_FAILED; \
        if (!serialize_fn(item, w->options.serialize_defaults, __VA_ARGS__, &tmp)) return TG3_ERR_OUT_OF_MEMORY; \
        { tg3_error_code err = tg3__writer_add_item(w, json_key, &tmp); tg3json_value_free(&tmp); return err; } \
    }

#define TG3__WRITER_ADD_SIMPLE(name, Type, json_key, serialize_fn) \
    TINYGLTF3_API tg3_error_code tg3_writer_add_##name(tg3_writer *w, const Type *item) { \
        tg3json_value tmp; \
        if (!item) return TG3_ERR_WRITE_FAILED; \
        if (!serialize_fn(item, w->options.serialize_defaults, &tmp)) return TG3_ERR_OUT_OF_MEMORY; \
        { tg3_error_code err = tg3__writer_add_item(w, json_key, &tmp); tg3json_value_free(&tmp); return err; } \
    }

TG3__WRITER_ADD_IMPL(buffer, tg3_buffer, "buffers", tg3__serialize_buffer, w->options.embed_buffers)
TG3__WRITER_ADD_SIMPLE(buffer_view, tg3_buffer_view, "bufferViews", tg3__serialize_buffer_view)
TG3__WRITER_ADD_SIMPLE(accessor, tg3_accessor, "accessors", tg3__serialize_accessor)
TG3__WRITER_ADD_SIMPLE(mesh, tg3_mesh, "meshes", tg3__serialize_mesh)
TG3__WRITER_ADD_SIMPLE(node, tg3_node, "nodes", tg3__serialize_node)
TG3__WRITER_ADD_SIMPLE(material, tg3_material, "materials", tg3__serialize_material)
TG3__WRITER_ADD_SIMPLE(texture, tg3_texture, "textures", tg3__serialize_texture)
TG3__WRITER_ADD_IMPL(image, tg3_image, "images", tg3__serialize_image, w->options.embed_images)
TG3__WRITER_ADD_SIMPLE(sampler, tg3_sampler, "samplers", tg3__serialize_sampler)
TG3__WRITER_ADD_SIMPLE(animation, tg3_animation, "animations", tg3__serialize_animation)
TG3__WRITER_ADD_SIMPLE(skin, tg3_skin, "skins", tg3__serialize_skin)
TG3__WRITER_ADD_SIMPLE(camera, tg3_camera, "cameras", tg3__serialize_camera)
TG3__WRITER_ADD_SIMPLE(scene, tg3_scene, "scenes", tg3__serialize_scene)
TG3__WRITER_ADD_SIMPLE(light, tg3_light, "lights", tg3__serialize_light)

#undef TG3__WRITER_ADD_IMPL
#undef TG3__WRITER_ADD_SIMPLE

TINYGLTF3_API tg3_error_code tg3_writer_end(tg3_writer *w) {
    char *json_str;
    size_t json_len;
    int32_t ok;
    if (!w || !w->begun || !w->chunk_fn) return TG3_ERR_WRITE_FAILED;
    if (tg3__json_tree_has_nonfinite(&w->root)) return TG3_ERR_SERIALIZE_FAILED;
    json_str = w->options.pretty_print
        ? tg3json_stringify_pretty(&w->root, 2, &json_len)
        : tg3json_stringify(&w->root, &json_len);
    if (!json_str) return TG3_ERR_OUT_OF_MEMORY;
    ok = w->chunk_fn((const uint8_t *)json_str, (uint64_t)json_len, w->user_data);
    TINYGLTF3_FREE(json_str);
    return ok ? TG3_OK : TG3_ERR_WRITE_FAILED;
}

TINYGLTF3_API void tg3_writer_destroy(tg3_writer *w) {
    if (!w) return;
    tg3json_value_free(&w->root);
    TINYGLTF3_FREE(w);
}
