/* Differential-testing harness: runs the real compiled verified-core C
 * functions on the inputs read from stdin (same format as formal/CDiff.lean). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The error stack allocates with TINYGLTF3_MALLOC / FREE: during `errs` cases
 * these go to the counting allocator below. */
static void *cd_sys_malloc(size_t size);
static void cd_sys_free(void *p);
#define TINYGLTF3_MALLOC(sz) cd_sys_malloc(sz)
#define TINYGLTF3_REALLOC(ptr, sz) realloc((ptr), (sz))
#define TINYGLTF3_FREE(ptr) cd_sys_free(ptr)
#include "../../tiny_gltf_v3.c"

static int hexval(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return c - 'A' + 10;
}

/* Counting user allocator for the arena cases: ids 100, 101, ... and a
 * byte budget, mirroring MiniC's allocStep. */
#define CD_MAXBLK 4096
static void *cd_raw[CD_MAXBLK];
static size_t cd_size[CD_MAXBLK];
static int cd_live[CD_MAXBLK];
static unsigned cd_n;
static unsigned long long cd_rem;
static int cd_bad, cd_frees;
static tg3_arena cd_arena;

static void *cd_alloc(size_t size, void *ud) {
    (void)ud;
    if (size > cd_rem || cd_n >= CD_MAXBLK) return NULL;
    cd_rem -= size;
    cd_raw[cd_n] = malloc(size ? size : 1);
    cd_size[cd_n] = size;
    cd_live[cd_n] = 1;
    return cd_raw[cd_n++];
}

static void cd_free(void *p, size_t size, void *ud) {
    unsigned i;
    (void)ud;
    if (p == (void *)&cd_arena) {
        if (size != sizeof(tg3_arena)) cd_bad = 1;
        cd_frees++;
        return;
    }
    for (i = 0; i < cd_n; ++i) {
        if (cd_raw[i] == p && cd_live[i]) {
            if (cd_size[i] != size) cd_bad = 1;
            cd_live[i] = 0;
            free(p);
            cd_frees++;
            return;
        }
    }
    cd_bad = 1;
}

static int cd_hook;

static void *cd_sys_malloc(size_t size) {
    return cd_hook ? cd_alloc(size, NULL) : malloc(size);
}

static void cd_sys_free(void *p) {
    unsigned i;
    if (!cd_hook) { free(p); return; }
    if (!p) return;
    for (i = 0; i < cd_n; ++i) {
        if (cd_raw[i] == p && cd_live[i]) { cd_free(p, cd_size[i], NULL); return; }
    }
    cd_bad = 1;
}

/* errs ALLOCBUDGET op ...: operations on one error stack, its contents, then
 * tg3_error_stack_free. r<sev>,<code> = tg3__error_record;
 * t<sev>,<code>,<n>,<hex> = tg3__error_record_text with a formatted message of length n. */
static void run_errs(const char *q) {
    struct { uint64_t a; tg3_error_stack es; uint64_t b; } w;
    static char hx[8192], text[4096];
    unsigned long long rem;
    unsigned i, sev, code, live = 0, idx = 0;
    int used, n;
    char kind;
    if (sscanf(q, "%llu%n", &rem, &used) != 1) { puts("BADLINE"); return; }
    q += used;
    cd_n = 0; cd_rem = rem; cd_bad = 0; cd_frees = 0; cd_hook = 1;
    memset(&w, 0x5a, sizeof(w));
    tg3_error_stack_init(&w.es);
    while (sscanf(q, " %c%u,%u%n", &kind, &sev, &code, &used) == 3) {
        q += used;
        if (kind == 'r') {
            tg3__error_record(&w.es, (tg3_severity)sev, (tg3_error_code)code, NULL, NULL, (int64_t)idx);
        } else {
            size_t len, k;
            char *exact;
            if (sscanf(q, ",%d,%8191s%n", &n, hx, &used) != 2) { puts("BADLINE"); break; }
            q += used;
            len = strlen(hx) / 2;
            for (k = 0; k < len; ++k) text[k] = (char)(hexval(hx[2 * k]) * 16 + hexval(hx[2 * k + 1]));
            exact = (char *)malloc(len);
            memcpy(exact, text, len);
            tg3__error_record_text(&w.es, (tg3_severity)sev, (tg3_error_code)code, NULL, exact, len, n);
            free(exact);
        }
        ++idx;
    }
    printf("E %d %u %u %u", (int)tg3_errors_has_error(&w.es), w.es.error_count, tg3_errors_count(&w.es), w.es.capacity);
    for (i = 0; i < tg3_errors_count(&w.es); ++i) {
        const tg3_error_entry *e = tg3_errors_get(&w.es, i);
        const unsigned char *c;
        printf(" %u,%u,%lld,", (unsigned)e->severity, (unsigned)e->code, (long long)e->byte_offset);
        if (!e->message) printf("N");
        for (c = (const unsigned char *)e->message; c && *c; ++c) printf("%02x", *c);
    }
    if (tg3_errors_get(&w.es, tg3_errors_count(&w.es))) printf(" GETBAD");
    tg3_error_stack_free(&w.es);
    cd_hook = 0;
    for (i = 0; i < cd_n; ++i) live += (unsigned)cd_live[i];
    printf(" D%d%s%s%s\n", cd_frees, cd_bad ? " FREEBAD" : "", live ? " LEAK" : "",
           (w.a != 0x5a5a5a5a5a5a5a5aull || w.b != w.a || w.es.entries || w.es.count || w.es.capacity ||
            w.es.has_error || w.es.error_count || w.es.owned_messages) ? " STRUCTBAD" : "");
}

static void cd_print_ptr(const void *p) {
    unsigned i;
    if (!p) { printf(" N"); return; }
    for (i = 0; i < cd_n; ++i) {
        const uint8_t *r = (const uint8_t *)cd_raw[i];
        if (cd_live[i] && (const uint8_t *)p >= r && (const uint8_t *)p < r + cd_size[i]) {
            printf(" %u:%lu", 100 + i, (unsigned long)((const uint8_t *)p - r));
            return;
        }
    }
    printf(" ?");
}

/* Canonical JSON document format (must match formal/CDiff.lean):
 *   N                     null
 *   B0 / B1               false / true
 *   I<decimal>            int64 (signed decimal)
 *   R<16 lowercase hex>   real, numeric IEEE binary64 bit pattern
 *   S<hexbytes> / S-      string bytes (empty is "-")
 *   A[<elem>,...]         array (empty: A[])
 *   O{<keyhex>:<value>,...} object, insertion order (empty: O{})
 * Empty object keys print as "-". */
static void cd_doc_value(const tg3json_value *v) {
    size_t i, j;
    if (!v) { printf("N"); return; }
    switch (v->type) {
    case TG3JSON_NULL:
        printf("N");
        break;
    case TG3JSON_BOOL:
        printf(v->u.boolean ? "B1" : "B0");
        break;
    case TG3JSON_INT:
        printf("I%lld", (long long)v->u.integer);
        break;
    case TG3JSON_REAL: {
        uint64_t bits;
        memcpy(&bits, &v->u.real, sizeof(bits));
        printf("R%016llx", (unsigned long long)bits);
        break;
    }
    case TG3JSON_STRING:
        printf("S");
        if (v->u.string.len == 0) printf("-");
        else for (i = 0; i < v->u.string.len; ++i)
            printf("%02x", (unsigned)(unsigned char)v->u.string.ptr[i]);
        break;
    case TG3JSON_ARRAY:
        printf("A[");
        for (i = 0; i < v->u.array.count; ++i) {
            if (i) printf(",");
            cd_doc_value(&v->u.array.items[i]);
        }
        printf("]");
        break;
    case TG3JSON_OBJECT:
        printf("O{");
        for (i = 0; i < v->u.object.count; ++i) {
            const tg3json_object_entry *e = &v->u.object.items[i];
            if (i) printf(",");
            if (e->key_len == 0) printf("-");
            else for (j = 0; j < e->key_len; ++j)
                printf("%02x", (unsigned)(unsigned char)e->key[j]);
            printf(":");
            cd_doc_value(e->value);
        }
        printf("}");
        break;
    default:
        printf("?");
        break;
    }
}

/* Every field of the Lean `Model` (formal/CDiff.lean, showModel). */
static void md_str(tg3_str s) {
    uint32_t i;
    if (!s.data || !s.len) { printf("-"); return; }
    for (i = 0; i < s.len; ++i) printf("%02x", (unsigned)(uint8_t)s.data[i]);
}
static void md_f(double d) { uint64_t w; memcpy(&w, &d, 8); printf("%llu", (unsigned long long)w); }
#define MD_LIST(n, body) do { uint32_t k_, n_ = (n); printf("%u[", n_); \
    for (k_ = 0; k_ < n_; ++k_) { if (k_) printf(","); body; } printf("]"); } while (0)
static void md_ints(const int32_t *p, uint32_t n) { MD_LIST(n, printf("%d", p[k_])); }
static void md_fs(const double *p, uint32_t n) { MD_LIST(n, md_f(p[k_])); }
static void md_strs(const tg3_str *p, uint32_t n) { MD_LIST(n, md_str(p[k_])); }
static void md_attr(const tg3_str_int_pair *a) { md_str(a->key); printf("=%d", a->value); }
static void md_attrs(const tg3_str_int_pair *p, uint32_t n) { MD_LIST(n, md_attr(&p[k_])); }
static void md_prim(const tg3_primitive *p) {
    md_attrs(p->attributes, p->attributes_count);
    printf(" %d %d %d ", p->material, p->indices, p->mode);
    MD_LIST(p->targets_count, md_attrs(p->targets[k_], p->target_attribute_counts[k_]));
}
static void md_acc(const tg3_accessor *a) {
    printf("%d %llu %d %d %llu %d ", a->buffer_view, (unsigned long long)a->byte_offset, a->normalized,
           a->component_type, (unsigned long long)a->count, a->type);
    md_fs(a->min_values, a->min_values_count); printf(" ");
    md_fs(a->max_values, a->max_values_count);
    printf(" %d %d %llu %d %d %d %llu", a->sparse.count, a->sparse.is_sparse,
           (unsigned long long)a->sparse.indices.byte_offset, a->sparse.indices.buffer_view,
           a->sparse.indices.component_type, a->sparse.values.buffer_view,
           (unsigned long long)a->sparse.values.byte_offset);
}
static void md_node(const tg3_node *n) {
    printf("%d %d %d %d %d ", n->camera, n->skin, n->mesh, n->light, n->emitter);
    md_ints(n->lods, n->lods_count); printf(" ");
    md_ints(n->children, n->children_count);
}
static void md_mat(const tg3_material *x) {
    const tg3_pbr_metallic_roughness *p = &x->pbr_metallic_roughness;
    md_fs(x->emissive_factor, 3); printf(" "); md_str(x->alpha_mode); printf(" ");
    md_f(x->alpha_cutoff); printf(" "); md_ints(x->lods, x->lods_count); printf(" ");
    md_fs(p->base_color_factor, 4);
    printf(" %d %d ", p->base_color_texture.index, p->base_color_texture.tex_coord);
    md_f(p->metallic_factor); printf(" "); md_f(p->roughness_factor);
    printf(" %d %d", p->metallic_roughness_texture.index, p->metallic_roughness_texture.tex_coord);
    printf(" %d %d ", x->normal_texture.index, x->normal_texture.tex_coord); md_f(x->normal_texture.scale);
    printf(" %d %d ", x->occlusion_texture.index, x->occlusion_texture.tex_coord); md_f(x->occlusion_texture.strength);
    printf(" %d %d", x->emissive_texture.index, x->emissive_texture.tex_coord);
}
static void md_chan(const tg3_animation_channel *c) { printf("%d %d ", c->sampler, c->target.node); md_str(c->target.path); }
static void md_asamp(const tg3_animation_sampler *c) { printf("%d %d ", c->input, c->output); md_str(c->interpolation); }
static void md_anim(const tg3_animation *a) {
    MD_LIST(a->channels_count, md_chan(&a->channels[k_])); printf(" ");
    MD_LIST(a->samplers_count, md_asamp(&a->samplers[k_]));
}
static void md_cam(const tg3_camera *c) {
    double v[8]; int i;
    v[0] = c->perspective.aspect_ratio; v[1] = c->perspective.yfov; v[2] = c->perspective.zfar; v[3] = c->perspective.znear;
    v[4] = c->orthographic.xmag; v[5] = c->orthographic.ymag; v[6] = c->orthographic.zfar; v[7] = c->orthographic.znear;
    md_str(c->type);
    for (i = 0; i < 8; ++i) { printf(" "); md_f(v[i]); }
}
/* The input, which may be freed already: data in it was borrowed. */
static uintptr_t md_in, md_in_end;
static void md_buffer(const tg3_buffer *b) {
    uintptr_t p = (uintptr_t)b->data.data;
    uint64_t i;
    printf("%llu %llu ", (unsigned long long)b->byte_length, (unsigned long long)b->data.count);
    if (p && p >= md_in && p <= md_in_end) printf("@%lu", (unsigned long)(p - md_in));
    else for (i = 0; i < b->data.count; ++i) printf("%02x", b->data.data[i]);
}
static void md_model(const tg3_model *m) {
    printf("v "); md_str(m->asset.version); printf(" sc %d eu ", m->default_scene);
    md_strs(m->extensions_used, m->extensions_used_count); printf(" er ");
    md_strs(m->extensions_required, m->extensions_required_count); printf(" th ");
    md_ints(m->thumbnails, m->thumbnails_count);
    printf(" bu "); MD_LIST(m->buffers_count, md_buffer(&m->buffers[k_]));
    printf(" bv "); MD_LIST(m->buffer_views_count, printf("%d %llu %llu %u %d", m->buffer_views[k_].buffer, (unsigned long long)m->buffer_views[k_].byte_offset, (unsigned long long)m->buffer_views[k_].byte_length, m->buffer_views[k_].byte_stride, m->buffer_views[k_].target));
    printf(" ac "); MD_LIST(m->accessors_count, md_acc(&m->accessors[k_]));
    printf(" me "); MD_LIST(m->meshes_count, const tg3_mesh *x = &m->meshes[k_]; MD_LIST(x->primitives_count, md_prim(&x->primitives[k_])));
    printf(" no "); MD_LIST(m->nodes_count, md_node(&m->nodes[k_]));
    printf(" ma "); MD_LIST(m->materials_count, md_mat(&m->materials[k_]));
    printf(" te "); MD_LIST(m->textures_count, printf("%d %d", m->textures[k_].sampler, m->textures[k_].source));
    printf(" sa "); MD_LIST(m->samplers_count, printf("%d %d %d %d", m->samplers[k_].min_filter, m->samplers[k_].mag_filter, m->samplers[k_].wrap_s, m->samplers[k_].wrap_t));
    printf(" im "); MD_LIST(m->images_count, printf("%d", m->images[k_].buffer_view));
    printf(" sk "); MD_LIST(m->skins_count, printf("%d %d ", m->skins[k_].inverse_bind_matrices, m->skins[k_].skeleton); md_ints(m->skins[k_].joints, m->skins[k_].joints_count));
    printf(" an "); MD_LIST(m->animations_count, md_anim(&m->animations[k_]));
    printf(" ca "); MD_LIST(m->cameras_count, md_cam(&m->cameras[k_]));
    printf(" se "); MD_LIST(m->scenes_count, md_ints(m->scenes[k_].nodes, m->scenes[k_].nodes_count); printf(" "); md_ints(m->scenes[k_].audio_emitters, m->scenes[k_].audio_emitters_count));
    printf(" li "); MD_LIST(m->lights_count, md_str(m->lights[k_].type); printf(" "); md_f(m->lights[k_].range));
    printf(" as "); MD_LIST(m->audio_sources_count, printf("%d", m->audio_sources[k_].buffer_view));
    printf(" ae "); MD_LIST(m->audio_emitters_count, printf("%d", m->audio_emitters[k_].source));
}

/* tg3__parse_from_json without callbacks or validation. bin: "-" .gltf file,
 * "n" GLB without a BIN chunk, otherwise the chunk size. */
static void run_model(const char *bin, unsigned req, unsigned long long bud, const char *hex, int full) {
    size_t len = strlen(hex) / 2, i, bn = 0;
    char *d = (char *)malloc(len + 1);
    uint8_t *bd = NULL;
    tg3json_value v;
    tg3json_parse_options opt;
    const char *errpos = NULL;
    tg3__parse_ctx ctx;
    tg3_error_stack es;
    tg3_model m;
    int r;
    for (i = 0; i < len; ++i) d[i] = (char)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
    memset(&v, 0, sizeof(v));
    memset(&opt, 0, sizeof(opt));
    opt.depth_limit = 100000;
    r = tg3json_parse_n_opts(d, len, &opt, &v, &errpos);
    free(d);
    if (!r) { puts("NODOC"); return; }
    cd_n = 0; cd_rem = 100000000; cd_bad = 0; cd_frees = 0;
    memset(&cd_arena, 0, sizeof(cd_arena));
    cd_arena.alloc.alloc = cd_alloc;
    cd_arena.alloc.free = cd_free;
    tg3__arena_init(&cd_arena, bud, 0, 1);
    memset(&ctx, 0, sizeof(ctx));
    tg3_error_stack_init(&es);
    ctx.errors = &es;
    ctx.arena = &cd_arena;
    ctx.opts.required_sections = req;
    if (strcmp(bin, "-") != 0) {
        ctx.is_binary = 1;
        if (strcmp(bin, "n") != 0) {
            bn = strtoul(bin, NULL, 10);
            bd = (uint8_t *)malloc(bn ? bn : 1);
            for (i = 0; i < bn; ++i) bd[i] = (uint8_t)(i * 31 + 7);
            ctx.bin_data = bd;
            ctx.bin_size = bn;
        }
    }
    memset(&m, 0x11, sizeof(m));
    tg3__model_init(&m);
    r = (int)tg3__parse_from_json(&ctx, &v, &m);
    tg3json_value_free(&v); /* the model must not point into the document */
    if (!ctx.has_error && !ctx.out_of_memory) { printf("%d ", r); md_model(&m); }
    else if (full) printf("%d E%d%d", r, ctx.has_error, ctx.out_of_memory);
    else printf("E");
    puts("");
    tg3_error_stack_free(&es);
    tg3__arena_destroy(&cd_arena);
    free(bd);
}

/* The public entry points. kind: j tg3_parse, g tg3_parse_glb, a tg3_parse_auto;
 * opt: "n" for NULL or
 * "required,strictness,indices,ranges,float32,budget[,max_file_size,borrow]".
 * full: print the error code. */
/* The error stack after a parse. A formatted message lives in the pool of the
 * stack; it is shown as "F", because the model does not compute its text. */
static void show_errors(const tg3_error_stack *es, int r) {
    uint32_t i;
    printf("%d %d %u %u", r, (int)tg3_errors_has_error(es), es->error_count, tg3_errors_count(es));
    for (i = 0; i < tg3_errors_count(es); ++i) {
        const tg3_error_entry *e = tg3_errors_get(es, i);
        const tg3__msg_block *b;
        const unsigned char *c;
        int pooled = 0;
        for (b = (const tg3__msg_block *)es->owned_messages; b; b = b->next)
            if (e->message >= b->data && e->message < b->data + b->cap) pooled = 1;
        printf(" %u,%u,%lld,", (unsigned)e->severity, (unsigned)e->code, (long long)e->byte_offset);
        if (pooled) printf("F");
        else if (!e->message) printf("N");
        else for (c = (const unsigned char *)e->message; *c; ++c) printf("%02x", *c);
        printf(",");
        if (!e->json_path) printf("N");
        else for (c = (const unsigned char *)e->json_path; *c; ++c) printf("%02x", *c);
    }
}

static void run_entry(char kind, const char *opt, const char *hex, int full) {
    size_t len = strcmp(hex, ".") == 0 ? 0 : strlen(hex) / 2, i;
    uint8_t *d = (uint8_t *)malloc(len ? len : 1);
    tg3_parse_options o, *op = NULL;
    tg3_error_stack es;
    tg3_model m;
    int r;
    for (i = 0; i < len; ++i) d[i] = (uint8_t)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
    if (strcmp(opt, "n") != 0) {
        unsigned req, st, vi, vr, f32;
        unsigned long long bud, mx = 0;
        int bor = 0;
        if (sscanf(opt, "%u,%u,%u,%u,%u,%llu,%llu,%d", &req, &st, &vi, &vr, &f32, &bud, &mx, &bor) < 6) { puts("BADLINE"); free(d); return; }
        tg3_parse_options_init(&o);
        o.required_sections = req;
        o.strictness = (tg3_strictness)st;
        o.validate_indices = (int32_t)vi;
        o.validate_ranges = (int32_t)vr;
        o.parse_float32 = (int32_t)f32;
        o.memory.memory_budget = bud;
        o.memory.arena_block_size = 1;
        o.max_external_file_size = mx;
        o.borrow_input_buffers = bor;
        op = &o;
    }
    tg3_error_stack_init(&es);
    memset(&m, 0x11, sizeof(m));
    r = kind == 'j' ? (int)tg3_parse(&m, &es, d, len, "", 0, op)
      : kind == 'g' ? (int)tg3_parse_glb(&m, &es, d, len, "", 0, op)
                    : (int)tg3_parse_auto(&m, &es, d, len, "", 0, op);
    md_in = (uintptr_t)d; md_in_end = md_in + len;
    free(d); /* without borrowing, the model must not point into the input */
    if (full == 2) show_errors(&es, r);
    else if (r == 0) { printf("0 "); md_model(&m); }
    else if (full) printf("E%d", r);
    else printf("E");
    puts("");
    tg3_model_free(&m);
    tg3_error_stack_free(&es);
}

/* Callbacks that follow a script; the same reading as `extStep` in MiniC.
 * They check the parser's side of the contract. */
static const uint8_t *cb_script;
static size_t cb_left;
static uint8_t *cb_open[4096];
static uint64_t cb_size[4096];
static unsigned cb_nopen;
static int cb_bad;
static volatile unsigned cb_sum;

static void cb_touch(const void *p, size_t n) {
    const uint8_t *b = (const uint8_t *)p;
    while (n--) cb_sum += *b++;
}

static void cb_take(void *out, size_t n) {
    size_t k = n < cb_left ? n : cb_left;
    memset(out, 0, n);
    memcpy(out, cb_script, k);
    cb_script += k;
    cb_left -= k;
}

/* One answer of the script (see "The callbacks" in Semantics.lean). */
static struct { uint8_t tag, raw[16]; const uint8_t *key, *data; uint32_t klen, n; } cb_a;

static void cb_skip(const uint8_t **p, uint32_t *n) {
    cb_take(n, 4);
    if (*n > cb_left) *n = (uint32_t)cb_left;
    *p = cb_script;
    cb_script += *n;
    cb_left -= *n;
}

static void cb_next(void) {
    size_t k = cb_left < 17 ? cb_left : 17;
    memset(&cb_a, 0, sizeof(cb_a));
    if (k > 1) memcpy(cb_a.raw, cb_script + 1, k - 1);
    cb_take(&cb_a.tag, 1);
    if (cb_a.tag <= 1) { uint8_t skip[16]; cb_take(skip, cb_a.tag == 0 ? 16 : 8); return; }
    cb_skip(&cb_a.key, &cb_a.klen);
    cb_skip(&cb_a.data, &cb_a.n);
}

static int32_t cb_read(uint8_t **out, uint64_t *size, const char *path, uint32_t len, void *ud) {
    uint8_t *f;
    (void)ud;
    cb_touch(path, (size_t)len + 1);
    if (path[len] != 0) cb_bad = 1;
    cb_next();
    if (cb_a.tag == 1) { *out = NULL; memcpy(size, cb_a.raw, 8); return 1; }
    if (cb_a.tag == 0 || (cb_a.tag == 2 && (cb_a.klen != len || memcmp(cb_a.key, path, len) != 0))) {
        memcpy(out, cb_a.raw, 8);
        memcpy(size, cb_a.raw + 8, 8);
        return 0;
    }
    f = (uint8_t *)malloc(cb_a.n ? cb_a.n : 1);
    memcpy(f, cb_a.data, cb_a.n);
    cb_open[cb_nopen] = f;
    cb_size[cb_nopen++] = cb_a.n;
    *out = f;
    *size = cb_a.n;
    return cb_a.tag;
}

static void cb_free(uint8_t *data, uint64_t size, void *ud) {
    (void)ud;
    if (cb_nopen == 0 || cb_open[cb_nopen - 1] != data || cb_size[cb_nopen - 1] != size) { cb_bad = 1; return; }
    cb_nopen--;
    free(data);
}

static tg3_stream_action cb_act(const void *p, size_t n) {
    uint32_t v;
    cb_touch(p, n);
    cb_next();
    memcpy(&v, cb_a.raw, 4);
    return (tg3_stream_action)v;
}
static tg3_stream_action cb_asset(const tg3_asset *a, void *ud) { (void)ud; return cb_act(a, sizeof(*a)); }
#define CB_ON(T) static tg3_stream_action cb_##T(const tg3_##T *x, int32_t i, void *ud) { (void)i; (void)ud; return cb_act(x, sizeof(*x)); }
CB_ON(buffer) CB_ON(buffer_view) CB_ON(accessor) CB_ON(mesh) CB_ON(node) CB_ON(material) CB_ON(texture)
CB_ON(image) CB_ON(sampler) CB_ON(animation) CB_ON(skin) CB_ON(camera) CB_ON(scene) CB_ON(light)

static uint8_t *cd_hex(const char *hex, size_t *n, size_t extra) {
    size_t len = strcmp(hex, ".") == 0 ? 0 : strlen(hex) / 2, i;
    uint8_t *d = (uint8_t *)calloc(len + extra ? len + extra : 1, 1);
    for (i = 0; i < len; ++i) d[i] = (uint8_t)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
    *n = len;
    return d;
}

/* cbf[err] KIND FLAGS OPT DIR SCRIPT HEX */
static void run_cbf(char kind, unsigned flags, const char *opt, const char *dirh, const char *sch, const char *hex, int errs) {
    size_t len, dl = 0, sl;
    uint8_t *d = cd_hex(hex, &len, 0), *sc = cd_hex(sch, &sl, 0);
    char *dir = strcmp(dirh, "-") == 0 ? NULL : (char *)cd_hex(dirh, &dl, 1);
    tg3_stream_callbacks st = { cb_asset, cb_buffer, cb_buffer_view, cb_accessor, cb_mesh, cb_node, cb_material, cb_texture,
                                cb_image, cb_sampler, cb_animation, cb_skin, cb_camera, cb_scene, cb_light, NULL };
    tg3_parse_options o;
    tg3_error_stack es;
    tg3_model m;
    unsigned req, sn, vi, vr, f32;
    unsigned long long bud, mx = 0;
    int r, bor = 0;
    if (sscanf(opt, "%u,%u,%u,%u,%u,%llu,%llu,%d", &req, &sn, &vi, &vr, &f32, &bud, &mx, &bor) < 6) { puts("BADLINE"); return; }
    tg3_parse_options_init(&o);
    o.required_sections = req;
    o.strictness = (tg3_strictness)sn;
    o.validate_indices = (int32_t)vi;
    o.validate_ranges = (int32_t)vr;
    o.parse_float32 = (int32_t)f32;
    o.memory.memory_budget = bud;
    o.memory.arena_block_size = 1;
    o.max_external_file_size = mx;
    o.borrow_input_buffers = bor;
    if (flags & 1) o.fs.read_file = cb_read;
    if (flags & 2) o.fs.free_file = cb_free;
    if (flags & 4) o.stream = &st;
    cb_script = sc; cb_left = sl; cb_nopen = 0; cb_bad = 0;
    tg3_error_stack_init(&es);
    memset(&m, 0x11, sizeof(m));
    r = kind == 'j' ? (int)tg3_parse(&m, &es, d, len, dir, (uint32_t)dl, &o)
      : kind == 'g' ? (int)tg3_parse_glb(&m, &es, d, len, dir, (uint32_t)dl, &o)
      : kind == 'f' ? (int)tg3_parse_file(&m, &es, dir, (uint32_t)dl, &o)
                    : (int)tg3_parse_auto(&m, &es, d, len, dir, (uint32_t)dl, &o);
    md_in = (uintptr_t)d; md_in_end = md_in + len;
    free(d);
    free(dir);
    if (errs) show_errors(&es, r);
    else {
        if (r == 0) { printf("0 "); md_model(&m); }
        else printf("E%d", r);
        printf(" X %u %lu", cb_nopen, (unsigned long)cb_left);
    }
    puts(cb_bad ? " CONTRACT" : "");
    while (cb_nopen) free(cb_open[--cb_nopen]);
    free(sc);
    tg3_model_free(&m);
    tg3_error_stack_free(&es);
}

/* The writer: parses a file, writes the model, and does both again with the
 * file it wrote. P: rejected, W: not written, = / ~: same / other file. */
static void run_writer(unsigned flags, const char *hex) {
    size_t len = strlen(hex) / 2, i;
    uint8_t *d = (uint8_t *)malloc(len ? len : 1);
    uint64_t size = len;
    uint8_t *first = NULL;
    uint64_t first_size = 0;
    tg3_parse_options po;
    tg3_write_options wo;
    int gen;
    for (i = 0; i < len; ++i) d[i] = (uint8_t)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
    tg3_parse_options_init(&po);
    po.validate_indices = 0;
    po.validate_ranges = 0;
    tg3_write_options_init(&wo);
    wo.pretty_print = flags & 1;
    wo.serialize_defaults = flags >> 1 & 1;
    wo.embed_buffers = flags >> 2 & 1;
    wo.write_binary = flags >> 3 & 1;
    wo.write_glb_64bit = flags >> 4 & 1;
    for (gen = 0; gen < 2; ++gen) {
        tg3_model m;
        uint8_t *out = NULL;
        uint64_t n = 0;
        tg3_error_code r = tg3_parse_auto(&m, NULL, gen ? first : d, gen ? first_size : size, "", 0, &po);
        if (r != TG3_OK) { tg3_model_free(&m); printf(gen ? " P" : "P"); break; }
        if (!gen && (flags & 32)) {
            m.ext.extensions = NULL; m.ext.extensions_count = 0;
#define STRIP(arr) for (i = 0; i < m.arr##_count; ++i) { tg3_extras_ext *e = (tg3_extras_ext *)&m.arr[i].ext; e->extensions = NULL; e->extensions_count = 0; }
            STRIP(nodes) STRIP(materials) STRIP(scenes)
        }
        r = tg3_write_to_memory(&m, NULL, &out, &n, &wo);
        tg3_model_free(&m);
        if (r != TG3_OK) { printf(gen ? " W" : "W"); break; }
        if (gen) {
            printf(n == first_size && memcmp(out, first, (size_t)n) == 0 ? " =" : " ~");
            tg3_write_free(out, &wo);
        } else {
            for (i = 0; i < n; ++i) printf("%02x", out[i]);
            first = out; first_size = n;
        }
    }
    puts("");
    tg3_write_free(first, &wo);
    free(d);
}

/* An extras tree with duplicate keys, every union tag, and null string
 * pointers. Mode 0 exercises omission, 1 defaults, 2 explicit defaults,
 * 3 a non-default texture factor, 4 an absent key pointer, and 5 an
 * unsupported tag. */
static void cd_members(unsigned id, unsigned mode, unsigned budget) {
    tg3_value vals[8] = {0}, root = {0};
    tg3_kv_pair kv[3] = {0};
    tg3_extension ex[2] = {0};
    tg3_extras_ext ee = {0};
    tg3json_value out;
    int32_t numbers[] = {4, -7};
    int32_t idx = mode ? 3 : -1;
    int wd = mode == 2, ok;
    double factor = mode == 3 ? 0.5 : 1.0;
    unsigned i;
    for (i = 0; i < 8; ++i) vals[i].type = (tg3_value_type)i;
    vals[1].bool_val = -2;
    vals[2].int_val = -9;
    vals[3].real_val = 0.5;
    vals[4].string_val = (tg3_str){"k", 1};
    kv[0].key = kv[1].key = (tg3_str){"k", 1};
    kv[0].value = vals[1];
    kv[1].value.type = TG3_VALUE_ARRAY;
    kv[1].value.array_data = vals;
    kv[1].value.array_count = 8;
    if (mode != 4) kv[2].key = (tg3_str){"X", 1};
    kv[2].value.type = TG3_VALUE_STRING;
    root.type = mode == 5 ? (tg3_value_type)8 : TG3_VALUE_OBJECT;
    root.object_data = kv;
    root.object_count = 3;
    ex[0].name = ex[1].name = (tg3_str){"X", 1};
    ex[0].value = vals[4];
    ex[1].value = vals[2];
    if (id >= 326) root = vals[2];
    ee.extras = &root;
    ee.extensions = ex;
    ee.extensions_count = 2;
    ee.id = (tg3_str){"k", 1};
    cd_n = cd_bad = cd_frees = 0;
    cd_rem = budget;
    cd_hook = 1;
    tg3json_value_init_object(&out);
    switch (id) {
    case 315: ok = tg3__serialize_ext_int(&out, "X", "k", idx); break;
    case 322: ok = tg3__serialize_ext_int_array(&out, "X", "k",
                    mode ? numbers : NULL, mode == 2 ? 0 : 2); break;
    case 324: ok = tg3__value_to_json(mode ? &root : NULL, &out); break;
    case 325: ok = tg3__serialize_extras_ext(&out, mode ? &ee : NULL); break;
    case 326: {
        tg3_texture_info ti = {idx, 0, ee};
        ok = tg3__serialize_texture_info(&out, "k", &ti, wd);
        break;
    }
    case 327: {
        tg3_normal_texture_info ti = {idx, 0, factor, ee};
        ok = tg3__serialize_normal_texture_info(&out, "k", &ti, wd);
        break;
    }
    case 328: {
        tg3_occlusion_texture_info ti = {idx, 0, factor, ee};
        ok = tg3__serialize_occlusion_texture_info(&out, "k", &ti, wd);
        break;
    }
    case 330: {
        tg3_asset asset = {0};
        if (mode == 1 || mode == 2) {
            asset.version = (tg3_str){"k", 1};
            asset.generator = mode == 1 ? (tg3_str){"A\0B", 3} : (tg3_str){NULL, 3};
            asset.min_version = (tg3_str){"X", mode == 1 ? 1 : 0};
            asset.copyright = (tg3_str){"k", 1};
        }
        if (mode == 1 || mode == 3) asset.ext = ee;
        tg3json_value_init_null(&out);
        ok = tg3__serialize_asset(&asset, wd, &out);
        if (!ok && out.type != TG3JSON_NULL) cd_bad = 1;
        break;
    }
    case 331: {
        uint8_t data[] = {0, 255, 1, 2};
        tg3_buffer buf = {0};
        if (mode == 1) buf.name = (tg3_str){"k", 1};
        if (mode == 2) buf.uri = (tg3_str){"X", 1};
        if (mode == 2 || mode == 3) buf.byte_length = 17;
        if (mode != 0) {
            buf.data.data = data;
            buf.data.count = mode >= 4 ? mode - 4 : 4;
        }
        ok = tg3__serialize_buffer(&buf, wd, mode != 3, &out);
        break;
    }
    case 332: {
        tg3_buffer_view bv = {0};
        bv.buffer = 2;
        bv.byte_length = mode == 3 ? UINT64_MAX : 12;
        if (mode == 1) {
            bv.name = (tg3_str){"k", 1};
            bv.byte_offset = 8;
            bv.byte_stride = 4;
            bv.target = 34962;
            bv.ext.id = (tg3_str){"X", 1};
        }
        ok = tg3__serialize_buffer_view(&bv, wd, &out);
        break;
    }
    case 333: {
        static const int types[] = {65, 3, 2, 4, -1, 34, 35, 36};
        double limits[] = {0.5, 1.0};
        tg3_accessor acc = {0};
        acc.buffer_view = mode == 3 ? 4 : -1;
        acc.component_type = 5126;
        acc.count = 3;
        acc.type = types[mode % 8];
        if (mode == 3) {
            acc.name = (tg3_str){"k", 1};
            acc.byte_offset = 8;
            acc.normalized = 1;
            acc.min_values = acc.max_values = limits;
            acc.min_values_count = 1;
            acc.max_values_count = 2;
        }
        if (mode == 1 || mode == 2) {
            acc.sparse.is_sparse = 1;
            acc.sparse.count = 1;
            acc.sparse.indices.buffer_view = 2;
            acc.sparse.indices.component_type = 5123;
            acc.sparse.values.buffer_view = 3;
            if (mode == 2) acc.sparse.indices.ext.id = (tg3_str){"X", 1};
        }
        ok = tg3__serialize_accessor(&acc, wd, &out);
        break;
    }
    case 340: {
        tg3_image img = {0};
        img.buffer_view = mode == 1 ? 3 : -1;
        if (mode) img.uri = (tg3_str){"X", 1};
        if (mode == 1) {
            img.name = img.mime_type = (tg3_str){"k", 1};
            img.ext.id = (tg3_str){"X", 1};
        }
        ok = tg3__serialize_image(&img, wd, mode == 2, &out);
        break;
    }
    case 341: {
        tg3_sampler s = {0};
        s.min_filter = mode == 1 ? 9729 : -1;
        s.mag_filter = mode == 1 ? 9728 : -1;
        s.wrap_s = mode == 1 ? 33071 : 10497;
        s.wrap_t = mode == 1 ? 33648 : 10497;
        if (mode == 1) {
            s.name = (tg3_str){"k", 1};
            s.ext.id = (tg3_str){"X", 1};
        }
        ok = tg3__serialize_sampler(&s, wd, &out);
        break;
    }
    case 342: {
        tg3_texture t = {0};
        t.sampler = mode == 1 ? 0 : -1;
        t.source = mode ? 2 : -1;
        if (mode == 1) {
            t.name = (tg3_str){"k", 1};
            t.ext.id = (tg3_str){"X", 1};
        }
        ok = tg3__serialize_texture(&t, wd, &out);
        break;
    }
    case 343: {
        tg3_audio_source a = {0};
        a.buffer_view = mode == 1 ? 0 : -1;
        if (mode) a.uri = (tg3_str){"X", 1};
        if (mode == 1) {
            a.name = a.mime_type = (tg3_str){"k", 1};
            a.ext.id = (tg3_str){"X", 1};
        }
        ok = tg3__serialize_audio_source(&a, wd, &out);
        break;
    }
    case 344: {
        tg3_file f = {0};
        if (mode) f.uri = (tg3_str){"X", 1};
        if (mode == 1) {
            f.mime_type = (tg3_str){"k", 1};
            f.ext.id = (tg3_str){"X", 1};
        }
        ok = tg3__serialize_file(&f, wd, &out);
        break;
    }
    default: ok = 0; cd_bad = 1;
    }
    if (id >= 331 && !ok && out.type != TG3JSON_NULL) cd_bad = 1;
    if (ok) {
        printf("1 ");
        cd_doc_value(&out);
    } else {
        printf("0");
    }
    tg3json_value_free(&out);
    if (cd_bad || cd_frees != cd_n) printf(" LEAK");
    cd_hook = 0;
    puts("");
}

int main(void) {
    static char line[1 << 20];
    while (fgets(line, sizeof(line), stdin)) {
        size_t n = strlen(line);
        while (n && (line[n - 1] == '\n' || line[n - 1] == '\r')) line[--n] = 0;
        if (strncmp(line, "frame", 5) == 0) {
            const char *hex = line[5] == ' ' ? line + 6 : line + 5;
            size_t len = strlen(hex) / 2, i;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            tg3__glb_frame f;
            tg3_error_code e;
            for (i = 0; i < len; ++i) d[i] = (uint8_t)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
            e = tg3__glb_frame_parse(d, (uint64_t)len, &f);
            if (e == TG3_OK) {
                printf("%d %llu %llu %llu %llu %d %d %d\n", (int)e,
                       (unsigned long long)f.json_off, (unsigned long long)f.json_len,
                       (unsigned long long)f.bin_off, (unsigned long long)f.bin_len,
                       f.has_json, f.has_bin, f.is64);
            } else {
                printf("%d\n", (int)e);
            }
            free(d);
        } else if (strncmp(line, "layout ", 7) == 0) {
            unsigned long long jl, bl;
            int is64;
            tg3__glb_frame f;
            uint64_t total = 0;
            int r;
            if (sscanf(line + 7, "%llu %llu %d", &jl, &bl, &is64) != 3) { puts("BADLINE"); continue; }
            r = tg3__glb_layout(jl, bl, is64, &f, &total);
            if (r) {
                printf("1 %llu %llu %llu %llu %llu %d %d %d\n", (unsigned long long)total,
                       (unsigned long long)f.json_off, (unsigned long long)f.json_len,
                       (unsigned long long)f.bin_off, (unsigned long long)f.bin_len,
                       f.has_json, f.has_bin, f.is64);
            } else {
                printf("0\n");
            }
        } else if (strncmp(line, "comp ", 5) == 0) {
            int32_t v = (int32_t)strtol(line + 5, NULL, 10);
            printf("%u\n", (unsigned)(uint32_t)tg3_component_size(v));
        } else if (strncmp(line, "ncomp ", 6) == 0) {
            int32_t v = (int32_t)strtol(line + 6, NULL, 10);
            printf("%u\n", (unsigned)(uint32_t)tg3_num_components(v));
        } else if (strncmp(line, "b64len ", 7) == 0) {
            unsigned long long n = strtoull(line + 7, NULL, 10);
            printf("%llu\n", (unsigned long long)tg3__b64_decoded_len((size_t)n));
        } else if (strncmp(line, "b64char ", 8) == 0) {
            unsigned long c = strtoul(line + 8, NULL, 10);
            printf("%u\n", (unsigned)(uint32_t)tg3__b64_decode_char((unsigned char)c));
        } else if (strncmp(line, "dur ", 4) == 0) {
            const char *hex = line + 4;
            size_t len = strlen(hex) / 2, i;
            char *d = (char *)malloc(len ? len : 1);
            for (i = 0; i < len; ++i) d[i] = (char)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
            printf("%d\n", tg3_is_data_uri(d, (uint32_t)len));
            free(d);
        } else if (strncmp(line, "b64trim ", 8) == 0) {
            const char *hex = line + 8;
            size_t len = strcmp(hex, ".") == 0 ? 0 : strlen(hex) / 2, i;
            char *d = (char *)malloc(len ? len : 1);
            for (i = 0; i < len; ++i) d[i] = (char)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
            printf("%llu\n", (unsigned long long)tg3__b64_trim_len(d, len));
            free(d);
        } else if (strncmp(line, "idx ", 4) == 0) {
            long long i;
            unsigned long long n;
            if (sscanf(line + 4, "%lld %llu", &i, &n) != 2) { puts("BADLINE"); continue; }
            printf("%d\n", tg3__idx_ok((int32_t)i, (uint32_t)n));
        } else if (strncmp(line, "optidx ", 7) == 0) {
            long long i;
            unsigned long long n;
            if (sscanf(line + 7, "%lld %llu", &i, &n) != 2) { puts("BADLINE"); continue; }
            printf("%d\n", tg3__opt_idx_ok((int32_t)i, (uint32_t)n));
        } else if (strncmp(line, "fits ", 5) == 0) {
            unsigned long long o, l, c;
            if (sscanf(line + 5, "%llu %llu %llu", &o, &l, &c) != 3) { puts("BADLINE"); continue; }
            printf("%d\n", tg3__range_fits((uint64_t)o, (uint64_t)l, (uint64_t)c));
        } else if (strncmp(line, "ct ", 3) == 0) {
            int32_t v = (int32_t)strtol(line + 3, NULL, 10);
            printf("%d\n", tg3__ct_ok_for_accessor(v));
        } else if (strncmp(line, "sct ", 4) == 0) {
            int32_t v = (int32_t)strtol(line + 4, NULL, 10);
            printf("%d\n", tg3__ct_ok_for_sparse_index(v));
        } else if (strncmp(line, "streqcnull ", 11) == 0) {
            const char *hex = line + 11;
            size_t la = strcmp(hex, ".") == 0 ? 0 : strlen(hex) / 2, i;
            char ba[256];
            tg3_str sa;
            if (la > sizeof(ba)) { puts("TOOBIG"); continue; }
            for (i = 0; i < la; ++i) ba[i] = (char)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
            sa.data = ba; sa.len = (uint32_t)la;
            printf("%d\n", tg3__str_eq_cstr(&sa, NULL));
        } else if (strncmp(line, "streqc ", 7) == 0) {
            char hexa[600], hexc[600];
            size_t la, lc, i;
            char ba[256], bc[256];
            tg3_str sa;
            if (sscanf(line + 7, "%599s %599s", hexa, hexc) != 2) { puts("BADLINE"); continue; }
            la = strcmp(hexa, ".") == 0 ? 0 : strlen(hexa) / 2;
            lc = strcmp(hexc, ".") == 0 ? 0 : strlen(hexc) / 2;
            if (la > sizeof(ba) || lc >= sizeof(bc)) { puts("TOOBIG"); continue; }
            for (i = 0; i < la; ++i) ba[i] = (char)(hexval(hexa[2 * i]) * 16 + hexval(hexa[2 * i + 1]));
            for (i = 0; i < lc; ++i) bc[i] = (char)(hexval(hexc[2 * i]) * 16 + hexval(hexc[2 * i + 1]));
            bc[lc] = 0;
            sa.data = ba; sa.len = (uint32_t)la;
            printf("%d\n", tg3__str_eq_cstr(&sa, bc));
        } else if (strncmp(line, "streq ", 6) == 0) {
            char hexa[600], hexb[600];
            size_t la, lb, i;
            char ba[256], bb[256];
            tg3_str sa, sb;
            if (sscanf(line + 6, "%599s %599s", hexa, hexb) != 2) { puts("BADLINE"); continue; }
            la = strcmp(hexa, ".") == 0 ? 0 : strlen(hexa) / 2;
            lb = strcmp(hexb, ".") == 0 ? 0 : strlen(hexb) / 2;
            if (la > sizeof(ba) || lb > sizeof(bb)) { puts("TOOBIG"); continue; }
            for (i = 0; i < la; ++i) ba[i] = (char)(hexval(hexa[2 * i]) * 16 + hexval(hexa[2 * i + 1]));
            for (i = 0; i < lb; ++i) bb[i] = (char)(hexval(hexb[2 * i]) * 16 + hexval(hexb[2 * i + 1]));
            sa.data = ba; sa.len = (uint32_t)la;
            sb.data = bb; sb.len = (uint32_t)lb;
            printf("%d\n", tg3__str_eq(&sa, &sb));
        } else if (strncmp(line, "i64span ", 8) == 0) {
            /* i64span HEX ("." = empty): tg3json__parse_int64_span over the bytes. */
            static char d[4096];
            const char *hex = line + 8;
            size_t len = 0, i;
            int64_t v = 0;
            int r;
            if (strcmp(hex, ".") != 0) {
                len = strlen(hex) / 2;
                for (i = 0; i < len; ++i) d[i] = (char)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
            }
            r = tg3json__parse_int64_span(d, d + len, &v);
            if (r) printf("1 %lld\n", (long long)v);
            else printf(v == 0 ? "0\n" : "0 WROTE\n");
        } else if (strncmp(line, "wrspec ", 7) == 0) {
            run_writer((unsigned)strtoul(line + 7, NULL, 10), strchr(line + 7, ' ') + 1);
        } else if (strncmp(line, "wr ", 3) == 0) {
            run_writer((unsigned)strtoul(line + 3, NULL, 10), strchr(line + 3, ' ') + 1);
        } else if (strncmp(line, "doc ", 4) == 0) {
            /* doc F32 HEX ("." = empty): complete document parse with
             * depth_limit=100000 and parse_float32=F32, then canonical tree. */
            unsigned f32 = 0;
            int off = 0;
            const char *hex;
            static char d[1 << 16];
            size_t len = 0, i;
            tg3json_value value;
            tg3json_parse_options opt;
            const char *errpos = NULL;
            int r;
            if (sscanf(line + 4, "%u %n", &f32, &off) != 1) { puts("BADLINE"); continue; }
            hex = line + 4 + off;
            if (strcmp(hex, ".") != 0) {
                len = strlen(hex) / 2;
                if (len > sizeof(d)) { puts("TOOBIG"); continue; }
                for (i = 0; i < len; ++i)
                    d[i] = (char)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
            }
            memset(&value, 0, sizeof(value));
            memset(&opt, 0, sizeof(opt));
            opt.depth_limit = 100000;
            opt.memory_budget = 0;
            opt.max_single_alloc = 0;
            opt.max_string_length = 0;
            opt.parse_float32 = (int)f32;
            r = tg3json_parse_n_opts(d, len, &opt, &value, &errpos);
            if (!r) {
                tg3json_value_free(&value);
                printf("0\n");
            } else {
                cd_doc_value(&value);
                printf("\n");
                tg3json_value_free(&value);
            }
        } else if (strncmp(line, "wbuf ", 5) == 0) {
            char a[513], b[513], x[256], y[256];
            unsigned c, i;
            int r1, r2, r3;
            tg3json__buffer buf = {0};
            if (sscanf(line + 5, "%llu %512s %u %512s", &cd_rem, a, &c, b) != 4) return 2;
            size_t nx = strlen(a) / 2, ny = strlen(b) / 2;
            for (i = 0; i < nx; ++i) x[i] = (char)(hexval(a[2*i])*16 + hexval(a[2*i+1]));
            for (i = 0; i < ny; ++i) y[i] = (char)(hexval(b[2*i])*16 + hexval(b[2*i+1]));
            cd_n = cd_bad = cd_frees = 0;
            cd_hook = 1;
            r1 = tg3json__buf_append(&buf, x, nx);
            r2 = tg3json__buf_putc(&buf, (char)c);
            r3 = tg3json__buf_append(&buf, y, ny);
            printf("%d%d%d %zu %llu ", r1, r2, r3, buf.cap, cd_rem);
            if (buf.data) {
                if (buf.len >= buf.cap) return 2;
                for (i = 0; i <= buf.len; ++i) printf("%02x", (unsigned char)buf.data[i]);
                cd_sys_free(buf.data);
            } else if (buf.len || buf.cap) return 2;
            else printf("-");
            if (cd_bad || cd_frees != cd_n) printf(" LEAK");
            cd_hook = 0;
            puts("");
        } else if (strncmp(line, "wopts ", 6) == 0) {
            struct {
                uint64_t before;
                tg3_write_options options;
                uint64_t after;
            } guarded;
            unsigned present, fill;
            size_t i;
            if (sscanf(line + 6, "%u %u", &present, &fill) != 2) return 1;
            memset(&guarded, (int)fill, sizeof guarded);
            tg3_write_options_init(present ? &guarded.options : NULL);
            for (i = 0; i < sizeof guarded; ++i)
                printf("%02x", (unsigned)((unsigned char *)&guarded)[i]);
            puts("");
        } else if (strncmp(line, "member ", 7) == 0) {
            unsigned id, mode, budget;
            if (sscanf(line + 7, "%u %u %u", &id, &mode, &budget) == 3)
                cd_members(id, mode, budget);
            else puts("BADLINE");
        } else if (strncmp(line, "stackarr ", 9) == 0) {
            unsigned budget, count, i;
            int32_t values[32];
            tg3json_value out;
            if (sscanf(line + 9, "%u %u", &budget, &count) != 2 || count > 32) {
                puts("BADLINE");
                continue;
            }
            for (i = 0; i < count; ++i) values[i] = (int32_t)i - 7;
            cd_n = cd_bad = cd_frees = 0;
            cd_rem = budget;
            cd_hook = 1;
            if (tg3__json_from_int_array(values, count, &out)) {
                printf("1 ");
                cd_doc_value(&out);
                tg3json_value_free(&out);
            } else {
                printf("0");
            }
            if (cd_bad || cd_frees != cd_n) printf(" LEAK");
            cd_hook = 0;
            puts("");
        } else if (strncmp(line, "ser ", 4) == 0) {
            /* ser BUDGET MODE INDENT HEX: parse JSON HEX, print
             * REFHEX <budgeted-result> where REFHEX is the hex of the
             * unlimited-budget serializer output (oracle tokens). */
            static char hx[1 << 17];
            static char d[1 << 16];
            static char refhx[1 << 17];
            unsigned budget, mode, indent, i;
            int off = 0, ok;
            tg3json_value value;
            const char *errpos = NULL;
            char *out = NULL, *refout = NULL;
            size_t olen = 0, rlen = 0, len;
            if (sscanf(line + 4, "%u %u %u %131071s%n", &budget, &mode, &indent, hx, &off) != 4) {
                puts("BADLINE");
                continue;
            }
            len = strlen(hx) / 2;
            for (i = 0; i < len && i < sizeof(d); ++i)
                d[i] = (char)(hexval(hx[2*i])*16 + hexval(hx[2*i+1]));
            cd_hook = 0;
            memset(&value, 0, sizeof(value));
            ok = tg3json_parse(d, d + len, 100000, &value, &errpos);
            if (!ok) {
                tg3json_value_free(&value);
                puts(". P");
                continue;
            }
            if (mode == 0) refout = tg3json_stringify(&value, &rlen);
            else refout = tg3json_stringify_pretty(&value, (int)indent, &rlen);
            if (!refout) {
                puts(". P");
                tg3json_value_free(&value);
                continue;
            }
            for (i = 0; i < rlen; ++i) {
                unsigned char c = (unsigned char)refout[i];
                refhx[2*i] = "0123456789abcdef"[c >> 4];
                refhx[2*i+1] = "0123456789abcdef"[c & 15];
            }
            refhx[2*rlen] = 0;
            cd_n = cd_bad = cd_frees = 0;
            cd_rem = budget;
            cd_hook = 1;
            if (mode == 0) out = tg3json_stringify(&value, &olen);
            else out = tg3json_stringify_pretty(&value, (int)indent, &olen);
            if (out) {
                printf("%s 1 %zu ", refhx, olen);
                if (olen == 0) printf(".");
                for (i = 0; i < olen; ++i) printf("%02x", (unsigned char)out[i]);
                if (out[olen] != 0) printf(" NULBAD");
                cd_sys_free(out);
            } else {
                printf("%s 0 0 -", refhx);
                if (olen != 0) printf(" LENBAD");
            }
            if (cd_bad || cd_frees != cd_n) printf(" LEAK");
            cd_hook = 0;
            free(refout);
            tg3json_value_free(&value);
            puts("");
        } else if (strncmp(line, "jstr ", 5) == 0) {
            /* jstr HEX ("." = empty): tg3json__parse_string_raw, no limits. */
            static char d[1 << 15];
            const char *hex = line + 5;
            size_t len = 0, i, olen = 0;
            char *out = NULL;
            tg3json__parser ps;
            int r;
            if (strcmp(hex, ".") != 0) {
                len = strlen(hex) / 2;
                for (i = 0; i < len; ++i) d[i] = (char)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
            }
            memset(&ps, 0, sizeof(ps));
            ps.cur = d;
            ps.end = d + len;
            r = tg3json__parse_string_raw(&ps, &out, &olen);
            if (r) {
                printf("1 ");
                if (olen == 0) printf("-");
                for (i = 0; i < olen; ++i) printf("%02x", (unsigned char)out[i]);
                printf(" %ld\n", (long)(ps.cur - d));
                if (out) free(out);
            } else {
                printf("0 @%ld%s\n", ps.error ? (long)(ps.error - d) : -1L, ps.sbuf ? " LEAK" : "");
            }
        } else if (strncmp(line, "f64 ", 4) == 0) {
            /* f64 HEX ("." = empty): tg3json__parse_f64_c with local scratch. */
            static char d[1 << 15];
            const char *hex = line + 4;
            size_t len = 0, i;
            tg3json__f64_scratch sc;
            double out;
            uint64_t sentinel = 0x1122334455667788ULL;
            uint64_t obits = 0;
            int r;
            if (strcmp(hex, ".") != 0) {
                len = strlen(hex) / 2;
                if (len > sizeof(d)) { puts("TOOBIG"); continue; }
                for (i = 0; i < len; ++i) d[i] = (char)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
            }
            memcpy(&out, &sentinel, sizeof(out));
            r = tg3json__parse_f64_c(d, d + len, &out, &sc);
            memcpy(&obits, &out, sizeof(obits));
            if (r) printf("R %016llx\n", (unsigned long long)obits);
            else printf("%s\n", obits == sentinel ? "0" : "0 MODIFIED");
        } else if (strncmp(line, "num ", 4) == 0) {
            /* num i|r HEX64: number narrowing on an INT or REAL value. */
            unsigned long long bits = strtoull(line + 6, NULL, 16);
            tg3json_value v;
            int32_t i32 = 0;
            uint64_t u64 = 0, dbits;
            double dv;
            memset(&v, 0, sizeof(v));
            v.type = line[4] == 'i' ? TG3JSON_INT : TG3JSON_REAL;
            memcpy(&v.u, &bits, sizeof(bits));
            if (tg3__json_number_to_int32(&v, &i32)) printf("(some %lu) ", (unsigned long)(uint32_t)i32);
            else printf("%s ", i32 ? "MODIFIED" : "none");
            if (tg3__json_number_to_uint64(&v, &u64)) printf("(some %llu) ", (unsigned long long)u64);
            else printf("%s ", u64 ? "MODIFIED" : "none");
            dv = tg3__json_number_to_double(&v);
            memcpy(&dbits, &dv, sizeof(dbits));
            printf("%llu\n", (unsigned long long)dbits);
        } else if (strncmp(line, "field ", 6) == 0) {
            /* field KIND REQ HEX: parse the document, then read member "k". */
            static char d[1 << 15];
            const char *hex = line + 10;
            size_t len = strlen(hex) / 2, i;
            char kind = line[6];
            int req = line[8] == '1', r, small = kind == 'i' || kind == 'b';
            tg3json_value v;
            tg3json_parse_options opt;
            const char *errpos = NULL;
            tg3__parse_ctx ctx;
            tg3_error_stack es;
            union { int32_t i; uint64_t u; double d; } out;
            if (len > sizeof(d)) { puts("TOOBIG"); continue; }
            for (i = 0; i < len; ++i) d[i] = (char)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
            memset(&v, 0, sizeof(v));
            memset(&opt, 0, sizeof(opt));
            opt.depth_limit = 100000;
            if (!tg3json_parse_n_opts(d, len, &opt, &v, &errpos)) { puts("NODOC"); continue; }
            memset(&ctx, 0, sizeof(ctx));
            memset(&out, 0x11, sizeof(out));
            tg3_error_stack_init(&es);
            ctx.errors = &es;
            r = kind == 'i' ? tg3__parse_int(&ctx, &v, "k", &out.i, req, "/p")
              : kind == 'u' ? tg3__parse_uint64(&ctx, &v, "k", &out.u, req, "/p")
              : kind == 'd' ? tg3__parse_double(&ctx, &v, "k", &out.d, req, "/p")
                            : tg3__parse_bool(&ctx, &v, "k", &out.i, req, "/p");
            if ((es.count != 0) != (ctx.has_error != 0)) puts("BADSTACK");
            else if (small) printf("%d %d %lu\n", r, ctx.has_error, (unsigned long)(uint32_t)out.i);
            else printf("%d %d %llu\n", r, ctx.has_error, (unsigned long long)out.u);
            tg3_error_stack_free(&es);
            tg3json_value_free(&v);
        } else if (strncmp(line, "afield ", 7) == 0) {
            /* afield KIND REQ BUDGET HEX: strings and arrays, with model memory
             * from an arena of BUDGET bytes (one block per allocation). */
            static char d[1 << 15];
            unsigned long long bud;
            char kind;
            int req, off = 0, r = 0;
            size_t len, i;
            uint32_t n, sentinel = 0x11111111u;
            tg3json_value v;
            tg3json_parse_options opt;
            const char *errpos = NULL;
            tg3__parse_ctx ctx;
            tg3_error_stack es;
            uint64_t raw[4];
            tg3_str str;
            const void *arr = NULL;
            if (sscanf(line + 7, "%c %d %llu %n", &kind, &req, &bud, &off) != 3) { puts("BADLINE"); continue; }
            len = strlen(line + 7 + off) / 2;
            if (len > sizeof(d)) { puts("TOOBIG"); continue; }
            for (i = 0; i < len; ++i)
                d[i] = (char)(hexval(line[7 + off + 2 * i]) * 16 + hexval(line[7 + off + 2 * i + 1]));
            memset(&v, 0, sizeof(v));
            memset(&opt, 0, sizeof(opt));
            opt.depth_limit = 100000;
            if (!tg3json_parse_n_opts(d, len, &opt, &v, &errpos)) { puts("NODOC"); continue; }
            cd_n = 0;
            cd_rem = 100000000;
            cd_bad = 0;
            cd_frees = 0;
            memset(&cd_arena, 0, sizeof(cd_arena));
            cd_arena.alloc.alloc = cd_alloc;
            cd_arena.alloc.free = cd_free;
            tg3__arena_init(&cd_arena, bud, 0, 1);
            memset(&ctx, 0, sizeof(ctx));
            tg3_error_stack_init(&es);
            ctx.errors = &es;
            ctx.arena = &cd_arena;
            memset(raw, 0x11, sizeof(raw));
            raw[0] = 0;
            str.data = NULL;
            str.len = sentinel;
            n = sentinel;
            if (kind == 'f') tg3__parse_number_to_fixed(&v, "k", (double *)raw, 3);
            else if (kind == 's') r = tg3__parse_string(&ctx, &v, "k", &str, req, "/p");
            else if (kind == 'n') r = tg3__parse_number_array(&ctx, &v, "k", (const double **)&arr, &n, req, "/p");
            else if (kind == 'i') r = tg3__parse_int_array(&ctx, &v, "k", (const int32_t **)&arr, &n, req, "/p");
            else r = tg3__parse_string_array(&ctx, &v, "k", (const tg3_str **)&arr, &n, req, "/p");
            tg3json_value_free(&v); /* results must not point into the document */
            if ((es.count != 0) != (ctx.has_error != 0)) printf("BADSTACK ");
            if (kind != 'f') printf("%d ", r);
            printf("%d %d", ctx.has_error, ctx.out_of_memory);
            if (kind == 'f') {
                for (i = 0; i < 4; ++i) printf(" %llu", (unsigned long long)raw[i]);
            } else if ((kind == 's' ? str.len : n) == sentinel) {
                printf(" U");
            } else {
                uint32_t cnt = kind == 's' ? 1u : n, k2;
                if (kind != 's') printf(" %u", n);
                if (kind != 's' && !arr) printf(" N");
                for (k2 = 0; k2 < cnt; ++k2) {
                    if (kind == 'n') {
                        uint64_t w;
                        memcpy(&w, (const double *)arr + k2, 8);
                        printf(" %llu", (unsigned long long)w);
                    } else if (kind == 'i') {
                        printf(" %u", (unsigned)((const int32_t *)arr)[k2]);
                    } else {
                        tg3_str e = kind == 's' ? str : ((const tg3_str *)arr)[k2];
                        uint32_t q2;
                        if (!e.data) { printf(" N%u", e.len); continue; }
                        printf(" s");
                        for (q2 = 0; q2 <= e.len; ++q2) printf("%02x", (unsigned)(uint8_t)e.data[q2]);
                    }
                }
            }
            puts("");
            tg3_error_stack_free(&es);
            tg3__arena_destroy(&cd_arena);
        } else if (strncmp(line, "mdl ", 4) == 0 || strncmp(line, "mdlspec ", 8) == 0) {
            char bin[24];
            unsigned req;
            unsigned long long bud = 0;
            int off = 0, full = line[3] == ' ';
            if (full ? sscanf(line, "mdl %23s %u %llu %n", bin, &req, &bud, &off) != 3
                     : sscanf(line, "mdlspec %23s %u %n", bin, &req, &off) != 2) { puts("BADLINE"); continue; }
            run_model(bin, req, bud, line + off, full);
        } else if (strncmp(line, "dtoa ", 5) == 0) {
            uint64_t bits = strtoull(line + 5, NULL, 16);
            double value;
            char token[64], *end;
            memcpy(&value, &bits, sizeof(value));
            end = tg3json__dtoa_c(value, token);
            fwrite(token, 1, (size_t)(end - token), stdout);
            putchar('\n');
        } else if (strncmp(line, "unit ", 5) == 0) {
            unsigned long long bits = strtoull(line + 5, NULL, 16);
            double v;
            memcpy(&v, &bits, sizeof(v));
            printf("%d\n", tg3__unit_interval(v));
        } else if (strncmp(line, "specrep ", 8) == 0) {
            /* tg3__spec_report with a real error stack: the returned
             * counter must equal what MiniC computes, and the number of
             * entries actually pushed must equal the counter increase
             * (the `.sink` pushes exactly once per executed call). */
            unsigned long r, mk, k;
            tg3__parse_ctx ctx;
            tg3_error_stack es;
            uint32_t ret;
            if (sscanf(line + 8, "%lu %lu %lu", &r, &mk, &k) != 3) { puts("BADLINE"); continue; }
            memset(&ctx, 0, sizeof(ctx));
            tg3_error_stack_init(&es);
            ctx.errors = &es;
            ret = tg3__spec_report(&ctx, (int32_t)TG3_SEVERITY_WARNING, (uint32_t)r,
                                   (uint32_t)mk, (uint32_t)k, "/x", "x", 7u);
            if (es.count != ret - (uint32_t)r) printf("PUSHMISMATCH %u %u\n", es.count, ret);
            else printf("%u\n", ret);
            tg3_error_stack_free(&es);
        } else if (strncmp(line, "entry", 5) == 0) {
            /* entry[spec] KIND OPT HEX */
            static char hx[1 << 20];
            char cmd[16], kd[4], op[128];
            if (sscanf(line, "%15s %3s %127s %1048575s", cmd, kd, op, hx) != 4) { puts("BADLINE"); continue; }
            run_entry(kd[0], op, hx, strcmp(cmd, "entryerr") == 0 ? 2 : strcmp(cmd, "entry") == 0);
        } else if (strncmp(line, "cbf", 3) == 0) {
            static char hx[1 << 20], sc[1 << 20], dr[1 << 15];
            char cmd[16], kd[4], op[160];
            unsigned fl;
            if (sscanf(line, "%15s %3s %u %159s %32767s %1048575s %1048575s", cmd, kd, &fl, op, dr, sc, hx) != 7) { puts("BADLINE"); continue; }
            run_cbf(kd[0], fl, op, dr, sc, hx, strcmp(cmd, "cbferr") == 0);
        } else if (strncmp(line, "errs ", 5) == 0) {
            run_errs(line + 5);
        } else if (strncmp(line, "arena ", 6) == 0) {
            /* arena BUDGET MAXSINGLE BLOCKSIZE ALLOCBUDGET n1 n2 ... :
             * tg3__arena_init, the allocations, then tg3__arena_destroy. */
            unsigned long long bud, maxs, rem, sz;
            unsigned bsz;
            int off = 0, used;
            const char *q;
            if (sscanf(line + 6, "%llu %llu %u %llu%n", &bud, &maxs, &bsz, &rem, &off) != 4) {
                puts("BADLINE");
                continue;
            }
            cd_n = 0;
            cd_rem = rem;
            cd_bad = 0;
            cd_frees = 0;
            memset(&cd_arena, 0, sizeof(cd_arena));
            cd_arena.alloc.alloc = cd_alloc;
            cd_arena.alloc.free = cd_free;
            tg3__arena_init(&cd_arena, bud, maxs, bsz);
            q = line + 6 + off;
            printf("A");
            while (sscanf(q, "%llu%n", &sz, &used) == 1) {
                cd_print_ptr(tg3__arena_alloc(&cd_arena, (size_t)sz));
                q += used;
            }
            tg3__arena_destroy(&cd_arena);
            printf(" D%d%s\n", cd_frees, cd_bad ? " FREEBAD" : "");
        } else if (strncmp(line, "astr ", 5) == 0) {
            /* astr BUDGET MAXSINGLE BLOCKSIZE ALLOCBUDGET hex1 hex2 ... ("-" = empty):
             * tg3__arena_strdup of each string, read every copy back, destroy. */
            unsigned long long bud, maxs, rem;
            unsigned bsz;
            int off = 0, used;
            const char *q;
            static char tok[1 << 16];
            static char *res[256];
            static size_t lens[256];
            unsigned k = 0, j;
            if (sscanf(line + 5, "%llu %llu %u %llu%n", &bud, &maxs, &bsz, &rem, &off) != 4) {
                puts("BADLINE");
                continue;
            }
            cd_n = 0;
            cd_rem = rem;
            cd_bad = 0;
            cd_frees = 0;
            memset(&cd_arena, 0, sizeof(cd_arena));
            cd_arena.alloc.alloc = cd_alloc;
            cd_arena.alloc.free = cd_free;
            tg3__arena_init(&cd_arena, bud, maxs, bsz);
            q = line + 5 + off;
            printf("S");
            while (k < 256 && sscanf(q, "%65535s%n", tok, &used) == 1) {
                static uint8_t src[1 << 15];
                size_t sl = 0;
                if (strcmp(tok, "-") != 0) {
                    for (sl = 0; tok[2 * sl] && tok[2 * sl + 1]; ++sl)
                        src[sl] = (uint8_t)(hexval(tok[2 * sl]) * 16 + hexval(tok[2 * sl + 1]));
                }
                res[k] = tg3__arena_strdup(&cd_arena, (const char *)src, sl);
                lens[k] = sl;
                cd_print_ptr(res[k]);
                ++k;
                q += used;
            }
            printf(" :");
            for (j = 0; j < k; ++j) {
                size_t i2;
                if (!res[j]) { printf(" -"); continue; }
                printf(" ");
                for (i2 = 0; i2 <= lens[j]; ++i2) printf("%02x", (unsigned)(uint8_t)res[j][i2]);
            }
            tg3__arena_destroy(&cd_arena);
            printf(" D%d%s\n", cd_frees, cd_bad ? " FREEBAD" : "");
        } else if (strncmp(line, "reprange ", 9) == 0) {
            /* tg3__rep_range: returns the range_fits verdict and pushes
             * exactly one entry when it fails. */
            unsigned long long o, l, c;
            tg3__parse_ctx ctx;
            tg3_error_stack es;
            int32_t ret;
            if (sscanf(line + 9, "%llu %llu %llu", &o, &l, &c) != 3) { puts("BADLINE"); continue; }
            memset(&ctx, 0, sizeof(ctx));
            tg3_error_stack_init(&es);
            ctx.errors = &es;
            ret = tg3__rep_range(&ctx, (uint64_t)o, (uint64_t)l, (uint64_t)c, "x");
            if (es.count != (ret ? 0u : 1u)) printf("PUSHMISMATCH %u %d\n", es.count, ret);
            else printf("%d\n", ret);
            tg3_error_stack_free(&es);
        } else if (strncmp(line, "idxrep ", 7) == 0) {
            /* tg3__idx_rep0: the returned counter, and one push per
             * counted error. */
            int e, ok;
            tg3__parse_ctx ctx;
            tg3_error_stack es;
            int32_t ret;
            if (sscanf(line + 7, "%d %d", &e, &ok) != 2) { puts("BADLINE"); continue; }
            memset(&ctx, 0, sizeof(ctx));
            tg3_error_stack_init(&es);
            ctx.errors = &es;
            ret = tg3__idx_rep0(&ctx, (int32_t)e, (int32_t)ok, "/x", "%d %u", 1, 2u);
            if ((int32_t)es.count != ret - (int32_t)e) printf("PUSHMISMATCH %u %d\n", es.count, ret);
            else printf("%d\n", ret);
            tg3_error_stack_free(&es);
        } else {
            puts("BADLINE");
        }
    }
    return 0;
}
