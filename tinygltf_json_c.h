#ifndef TINYGLTF_JSON_C_H_
#define TINYGLTF_JSON_C_H_

/*
 * Floating-point conversion attribution:
 *
 * - JSON number parsing in this C11 port is based on fast_float.
 *   Upstream: https://github.com/fastfloat/fast_float
 *   Copyright (c) 2021 The fast_float authors.
 *   License: Apache License 2.0, MIT License, or Boost Software License 1.0.
 *
 * - JSON number serialization in this C11 port is based on Dragonbox-style
 *   shortest round-trippable binary floating-point to decimal conversion.
 *   Upstream: https://github.com/jk-jeon/dragonbox
 *   Copyright 2020-2024 Junekey Jeon.
 *   License: Apache License 2.0 with LLVM Exceptions, or Boost Software
 *   License 1.0.
 */

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef enum tg3json_type {
    TG3JSON_NULL = 0,
    TG3JSON_BOOL = 1,
    TG3JSON_INT = 2,
    TG3JSON_REAL = 3,
    TG3JSON_STRING = 4,
    TG3JSON_ARRAY = 5,
    TG3JSON_OBJECT = 6
} tg3json_type;

typedef struct tg3json_value tg3json_value;

typedef struct tg3json_string {
    char *ptr;
    size_t len;
} tg3json_string;

typedef struct tg3json_array {
    tg3json_value *items;
    size_t count;
} tg3json_array;

typedef struct tg3json_object_entry {
    char *key;
    size_t key_len;
    tg3json_value *value;
} tg3json_object_entry;

typedef struct tg3json_object {
    tg3json_object_entry *items;
    size_t count;
} tg3json_object;

struct tg3json_value {
    tg3json_type type;
    union {
        int boolean;
        int64_t integer;
        double real;
        tg3json_string string;
        tg3json_array array;
        tg3json_object object;
    } u;
};

int tg3json_parse_n(const char *data, size_t len, size_t depth_limit,
                    tg3json_value *out_value, const char **out_error_pos);
int tg3json_parse(const char *begin, const char *end, size_t depth_limit,
                  tg3json_value *out_value, const char **out_error_pos);
typedef struct tg3json_parse_options {
    size_t depth_limit;       /* 0 = default */
    size_t memory_budget;     /* 0 = unlimited */
    size_t max_single_alloc;  /* 0 = unlimited */
    size_t max_string_length; /* 0 = unlimited */
    int parse_float32;        /* 1 = round JSON reals to float */
} tg3json_parse_options;
int tg3json_parse_n_opts(const char *data, size_t len,
                         const tg3json_parse_options *options,
                         tg3json_value *out_value,
                         const char **out_error_pos);
void tg3json_value_free(tg3json_value *value);
void tg3json_value_init_null(tg3json_value *value);
void tg3json_value_init_bool(tg3json_value *value, int boolean_value);
void tg3json_value_init_int(tg3json_value *value, int64_t integer_value);
void tg3json_value_init_real(tg3json_value *value, double real_value);
int tg3json_value_init_string_n(tg3json_value *value, const char *str, size_t len);
int tg3json_value_init_string(tg3json_value *value, const char *str);
void tg3json_value_init_array(tg3json_value *value);
void tg3json_value_init_object(tg3json_value *value);
int tg3json_value_copy(tg3json_value *dst, const tg3json_value *src);

const tg3json_value *tg3json_object_get(const tg3json_value *object,
                                        const char *key);
const tg3json_value *tg3json_object_get_n(const tg3json_value *object,
                                          const char *key, size_t key_len);
tg3json_value *tg3json_object_get_mut(tg3json_value *object, const char *key);
tg3json_value *tg3json_object_get_mut_n(tg3json_value *object,
                                        const char *key, size_t key_len);
const tg3json_object_entry *tg3json_object_at(const tg3json_value *object,
                                              size_t index);
size_t tg3json_object_size(const tg3json_value *object);
int tg3json_object_set_take_n(tg3json_value *object, const char *key, size_t key_len,
                              tg3json_value *value);
int tg3json_object_set_take(tg3json_value *object, const char *key,
                            tg3json_value *value);
int tg3json_object_set_copy_n(tg3json_value *object, const char *key, size_t key_len,
                              const tg3json_value *value);
int tg3json_object_set_copy(tg3json_value *object, const char *key,
                            const tg3json_value *value);
const tg3json_value *tg3json_array_get(const tg3json_value *array, size_t index);
size_t tg3json_array_size(const tg3json_value *array);
int tg3json_array_append_take(tg3json_value *array, tg3json_value *value);
int tg3json_array_append_copy(tg3json_value *array, const tg3json_value *value);
char *tg3json_stringify(const tg3json_value *value, size_t *out_len);
char *tg3json_stringify_pretty(const tg3json_value *value, int indent, size_t *out_len);

#ifdef __cplusplus
} /* extern "C" */
#endif

#ifdef TINYGLTF_JSON_C_IMPLEMENTATION

/* TG3JSON_USE_STDLIB_FPCONV only selects how the *writer* produces the
 * digits of a double (snprintf("%.17g") vs. the built-in digit loop).  The
 * reader always uses the exact converter below, so parsing is correctly
 * rounded and locale independent on every platform. */
#ifndef TINYGLTF_JSON_NO_STDLIB
  #include <stdlib.h>
  #include <string.h>
  #include <stdio.h>
  #include <float.h>
#if defined(_MSC_VER) || (defined(LDBL_MANT_DIG) && LDBL_MANT_DIG <= 53)
#define TG3JSON_USE_STDLIB_FPCONV 1
#endif
#endif
#ifndef TG3JSON_USE_STDLIB_FPCONV
#define TG3JSON_USE_STDLIB_FPCONV 0
#endif

#ifdef TINYGLTF_JSON_NO_STDLIB
static void *tg3json__memcpy_fallback(void *dst, const void *src, size_t sz) {
    unsigned char *d = (unsigned char *)dst;
    const unsigned char *s = (const unsigned char *)src;
    while (sz--) *d++ = *s++;
    return dst;
}

static void *tg3json__memset_fallback(void *dst, int val, size_t sz) {
    unsigned char *d = (unsigned char *)dst;
    while (sz--) *d++ = (unsigned char)val;
    return dst;
}

static int tg3json__memcmp_fallback(const void *a, const void *b, size_t sz) {
    const unsigned char *pa = (const unsigned char *)a;
    const unsigned char *pb = (const unsigned char *)b;
    while (sz--) {
        if (*pa != *pb) return (int)*pa - (int)*pb;
        ++pa;
        ++pb;
    }
    return 0;
}

static size_t tg3json__strlen_fallback(const char *str) {
    const char *p = str;
    while (*p) ++p;
    return (size_t)(p - str);
}

#endif

#ifndef TINYGLTF_JSON_MALLOC
#ifdef TINYGLTF_JSON_NO_STDLIB
#define TINYGLTF_JSON_MALLOC(sz) NULL
#else
#define TINYGLTF_JSON_MALLOC(sz) malloc(sz)
#endif
#endif
#ifndef TINYGLTF_JSON_REALLOC
#ifdef TINYGLTF_JSON_NO_STDLIB
#define TINYGLTF_JSON_REALLOC(ptr, sz) NULL
#else
#define TINYGLTF_JSON_REALLOC(ptr, sz) realloc(ptr, sz)
#endif
#endif
#ifndef TINYGLTF_JSON_FREE
#ifdef TINYGLTF_JSON_NO_STDLIB
#define TINYGLTF_JSON_FREE(ptr) ((void)(ptr))
#else
#define TINYGLTF_JSON_FREE(ptr) free(ptr)
#endif
#endif

#ifndef TINYGLTF_JSON_MEMCPY
#ifdef TINYGLTF_JSON_NO_STDLIB
#define TINYGLTF_JSON_MEMCPY(dst, src, sz) tg3json__memcpy_fallback((dst), (src), (sz))
#else
#define TINYGLTF_JSON_MEMCPY(dst, src, sz) memcpy(dst, src, sz)
#endif
#endif
#ifndef TINYGLTF_JSON_MEMSET
#ifdef TINYGLTF_JSON_NO_STDLIB
#define TINYGLTF_JSON_MEMSET(dst, val, sz) tg3json__memset_fallback((dst), (val), (sz))
#else
#define TINYGLTF_JSON_MEMSET(dst, val, sz) memset(dst, val, sz)
#endif
#endif
#ifndef TINYGLTF_JSON_MEMCMP
#ifdef TINYGLTF_JSON_NO_STDLIB
#define TINYGLTF_JSON_MEMCMP(a, b, sz) tg3json__memcmp_fallback((a), (b), (sz))
#else
#define TINYGLTF_JSON_MEMCMP(a, b, sz) memcmp(a, b, sz)
#endif
#endif
#ifndef TINYGLTF_JSON_STRLEN
#ifdef TINYGLTF_JSON_NO_STDLIB
#define TINYGLTF_JSON_STRLEN(str) tg3json__strlen_fallback((str))
#else
#define TINYGLTF_JSON_STRLEN(str) strlen(str)
#endif
#endif

static size_t tg3json__itoa(int64_t value, char *buf) {
    uint64_t val;
    size_t i, lo, hi;
    if (value < 0) {
        buf[0] = '-';
        val = (value == -9223372036854775807LL - 1) ? 9223372036854775808ULL : (uint64_t)(-value);
        lo = 1;
    } else {
        val = (uint64_t)value;
        lo = 0;
    }
    if (val == 0) {
        buf[lo] = '0';
        buf[lo + 1] = '\0';
        return lo + 1;
    }
    i = lo;
    while (val > 0) {
        buf[i] = (char)('0' + (val % 10));
        i = i + 1;
        val = val / 10;
    }
    hi = i - 1;
    while (lo < hi) {
        char t = buf[lo];
        buf[lo] = buf[hi];
        buf[hi] = t;
        lo = lo + 1;
        hi = hi - 1;
    }
    buf[i] = '\0';
    return i;
}

#if !TG3JSON_USE_STDLIB_FPCONV
static size_t tg3json__utoa(uint64_t value, char *buf) {
    uint64_t val = value;
    size_t i, lo, hi;
    if (val == 0) {
        buf[0] = '0';
        buf[1] = '\0';
        return 1;
    }
    lo = 0;
    i = lo;
    while (val > 0) {
        buf[i] = (char)('0' + (val % 10));
        i = i + 1;
        val = val / 10;
    }
    hi = i - 1;
    while (lo < hi) {
        char t = buf[lo];
        buf[lo] = buf[hi];
        buf[hi] = t;
        lo = lo + 1;
        hi = hi - 1;
    }
    buf[i] = '\0';
    return i;
}
#endif  /* !TG3JSON_USE_STDLIB_FPCONV */

static uint64_t tg3json__double_bits(double v) {
    uint64_t bits = 0;
    TINYGLTF_JSON_MEMCPY(&bits, &v, sizeof(bits));
    return bits;
}

static int tg3json__is_nan_bits(uint64_t bits) {
    return ((bits & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL) &&
           ((bits & 0x000fffffffffffffULL) != 0);
}

static int tg3json__is_inf_bits(uint64_t bits) {
    return (bits & 0x7fffffffffffffffULL) == 0x7ff0000000000000ULL;
}


/* ---- Exact decimal -> binary64 conversion --------------------------------
 *
 * Correctly rounded (round to nearest, ties to even), locale independent and
 * free of libc: the JSON parser must produce identical bits on every platform.
 *
 * A token is read as  v = D * 10^e10  where D is the integer formed by the
 * first TG3JSON_F64_MAX_DIGITS significant decimal digits; any further
 * nonzero digit sets `sticky`.  A midpoint between two adjacent binary64
 * values is a dyadic rational with at most 767 significant decimal digits, so
 * with 800 digits kept no midpoint can lie strictly inside the half-open
 * interval [D*10^e10, (D+1)*10^e10).  The only undecided case is
 * D*10^e10 == midpoint, which `sticky` resolves.
 *
 * The value is evaluated exactly as (D * 5^e10) / 5^(-e10) * 2^e10 in fixed
 * width big integers, then divided once with the remainder deciding the
 * rounding direction.
 */

#define TG3JSON_F64_MAX_DIGITS 800
/* 5888 bits.  Worst intermediate: 800-digit D * 5^309 shifted left by 1383
 * (~4760 bits); the denominator side peaks at ~4790 bits. */
#define TG3JSON_F64_LIMBS 184
#define TG3JSON_F64_OVERFLOW_DECEXP 309
#define TG3JSON_F64_UNDERFLOW_DECEXP (-350)
/* INT64_MAX + 1001: a saturated exponent magnitude can never be cancelled
 * by an integer-part length of at most INT64_MAX to reach |dec_exp| <= 1000. */
#define TG3JSON_F64_EXP_SAT 9223372036854776808ULL
#define TG3JSON_F64_EXP_CLAMP 1000

static double tg3json__double_from_bits(uint64_t bits) {
    double v = 0.0;
    TINYGLTF_JSON_MEMCPY(&v, &bits, sizeof(v));
    return v;
}

/* Round a finite binary64 bit pattern through binary32 (nearest, ties even)
 * and return the widened binary64 bit pattern.  Pure integer arithmetic so
 * the conversion is identical everywhere and mechanically translatable. */
static uint64_t tg3json__f64_to_f32_widen_bits(uint64_t bits) {
    uint64_t sign = bits >> 63;
    uint64_t exp = (bits >> 52) & 0x7FFULL;
    uint64_t mant = bits & 0xFFFFFFFFFFFFFULL;
    uint64_t M, q, rem, half, m32, fbits;
    int e, s;
    if (exp == 0x7FFULL) return bits;
    if (exp == 0) return sign << 63;
    e = (int)exp - 1023;
    M = 0x10000000000000ULL | mant;
    if (e < -150) return sign << 63;
    if (e < -126) {
        s = -(e + 97);
        q = M >> s;
        rem = M & ((1ULL << s) - 1ULL);
        half = 1ULL << (s - 1);
        if (rem > half || (rem == half && (q & 1ULL) != 0)) q += 1;
        if (q >= 0x800000ULL) return (sign << 63) | (0x381ULL << 52);
        if (q == 0) return sign << 63;
        m32 = q;
        e = 897;
        while ((m32 & 0x800000ULL) == 0) {
            m32 <<= 1;
            e -= 1;
        }
        return (sign << 63) | ((uint64_t)e << 52) | ((m32 & 0x7FFFFFULL) << 29);
    }
    q = M >> 29;
    rem = M & 0x1FFFFFFFULL;
    half = 0x10000000ULL;
    if (rem > half || (rem == half && (q & 1ULL) != 0)) q += 1;
    if (q == 0x1000000ULL) {
        q = 0x800000ULL;
        e += 1;
    }
    if (e > 127) return (sign << 63) | 0x7FF0000000000000ULL;
    fbits = (uint64_t)(e + 127);
    return (sign << 63) | ((fbits + 896ULL) << 52) | ((q & 0x7FFFFFULL) << 29);
}

typedef struct {
    uint32_t w[TG3JSON_F64_LIMBS];
    int      len; /* significant limbs; w[len..] are never read */
} tg3json__bn;

typedef struct {
    char        digs[TG3JSON_F64_MAX_DIGITS];
    tg3json__bn num;
    tg3json__bn den;
    tg3json__bn tmp;
    int         neg;
    int         ndig;
    int         sticky;
    int         seen_nz;
    int         exp_sign;
    int64_t     int_count;
    int64_t     lead_zeros;
    uint64_t    exp_mag;
} tg3json__f64_scratch;

static void tg3json__bn_zero(tg3json__bn *a) { a->len = 0; }

static void tg3json__bn_norm(tg3json__bn *a) {
    while (a->len > 0 && a->w[a->len - 1] == 0u) a->len -= 1;
}

static void tg3json__bn_copy(tg3json__bn *dst, const tg3json__bn *src) {
    int i;
    for (i = 0; i < src->len; ++i) dst->w[i] = src->w[i];
    dst->len = src->len;
}

static int tg3json__bn_mul_small(tg3json__bn *a, uint32_t m) {
    uint64_t carry = 0;
    int i;
    for (i = 0; i < a->len; ++i) {
        uint64_t cur = (uint64_t)a->w[i] * (uint64_t)m + carry;
        a->w[i] = (uint32_t)cur;
        carry = cur >> 32;
    }
    if (carry != 0) {
        if (a->len >= TG3JSON_F64_LIMBS) return 0;
        a->w[a->len] = (uint32_t)carry;
        ++a->len;
    }
    return 1;
}

static int tg3json__bn_add_small(tg3json__bn *a, uint32_t v) {
    uint64_t carry = v;
    int i;
    for (i = 0; i < a->len && carry != 0; ++i) {
        uint64_t cur = (uint64_t)a->w[i] + carry;
        a->w[i] = (uint32_t)cur;
        carry = cur >> 32;
    }
    if (carry != 0) {
        if (a->len >= TG3JSON_F64_LIMBS) return 0;
        a->w[a->len] = (uint32_t)carry;
        ++a->len;
    }
    if (a->len == 0 && v != 0) {
        a->w[0] = v;
        a->len = 1;
    }
    return 1;
}

/* floor(log2(a)) + 1, or 0 for zero. */
static int tg3json__bn_bitlen(const tg3json__bn *a) {
    uint32_t x;
    int b = 0;
    if (a->len == 0) return 0;
    x = a->w[a->len - 1];
    while (x != 0u) { x >>= 1; ++b; }
    return (a->len - 1) * 32 + b;
}

static int tg3json__bn_cmp(const tg3json__bn *a, const tg3json__bn *b) {
    int i;
    if (a->len != b->len) return a->len > b->len ? 1 : -1;
    for (i = a->len - 1; i >= 0; --i) {
        if (a->w[i] != b->w[i]) return a->w[i] > b->w[i] ? 1 : -1;
    }
    return 0;
}

/* a <<= k.  Returns 0 (leaving a unmodified) if the result does not fit. */
static int tg3json__bn_shl(tg3json__bn *a, int k) {
    int words, bits, i;
    uint32_t carry;
    if (k <= 0 || a->len == 0) return 1;
    if (tg3json__bn_bitlen(a) + k > (int)(TG3JSON_F64_LIMBS * 32)) return 0;
    words = k / 32;
    bits = k % 32;
    if (a->len + words + (bits != 0 ? 1 : 0) > TG3JSON_F64_LIMBS) return 0;
    if (words > 0) {
        for (i = a->len - 1; i >= 0; --i) a->w[i + words] = a->w[i];
        for (i = 0; i < words; ++i) a->w[i] = 0u;
        a->len += words;
    }
    if (bits > 0) {
        carry = 0u;
        for (i = words; i < a->len; ++i) {
            uint32_t cur = a->w[i];
            a->w[i] = (cur << bits) | carry;
            carry = cur >> (32 - bits);
        }
        if (carry != 0u) {
            a->w[a->len] = carry;
            ++a->len;
        }
    }
    tg3json__bn_norm(a);
    return 1;
}

/* Compare `a` with (b << k), where k >= 0. */
static int tg3json__bn_cmp_shl(const tg3json__bn *a, const tg3json__bn *b, int k) {
    int words = k / 32;
    int bits = k % 32;
    int blen = b->len + words + (bits != 0 ? 1 : 0);
    int i;
    if (b->len == 0) return a->len == 0 ? 0 : 1;
    if (bits != 0 && (b->w[b->len - 1] >> (32 - bits)) == 0u) blen -= 1;
    if (a->len != blen) return a->len > blen ? 1 : -1;
    for (i = blen - 1; i >= 0; --i) {
        int idx = i - words;
        uint32_t v = 0u;
        if (idx >= 0 && idx < b->len) {
            v = bits ? (b->w[idx] << bits) : b->w[idx];
            if (bits != 0 && idx - 1 >= 0) v |= b->w[idx - 1] >> (32 - bits);
        } else if (bits != 0 && idx == b->len) {
            v = b->w[b->len - 1] >> (32 - bits);
        }
        if (a->w[i] != v) return a->w[i] > v ? 1 : -1;
    }
    return 0;
}

/* a -= (b << k), requires a >= (b << k). */
static void tg3json__bn_sub_shl(tg3json__bn *a, const tg3json__bn *b, int k) {
    int words = k / 32;
    int bits = k % 32;
    int n = a->len;
    int64_t borrow = 0;
    int i;
    for (i = 0; i < n; ++i) {
        int idx = i - words;
        uint32_t v = 0u;
        int64_t cur;
        if (idx >= 0 && idx < b->len) {
            v = bits ? (b->w[idx] << bits) : b->w[idx];
            if (bits != 0 && idx - 1 >= 0) v |= b->w[idx - 1] >> (32 - bits);
        } else if (bits != 0 && idx == b->len) {
            v = b->w[b->len - 1] >> (32 - bits);
        }
        cur = (int64_t)a->w[i] - (int64_t)v - borrow;
        if (cur < 0) {
            cur += (int64_t)1 << 32;
            borrow = 1;
        } else {
            borrow = 0;
        }
        a->w[i] = (uint32_t)cur;
    }
    tg3json__bn_norm(a);
}

static inline int tg3json__bn_bitlen_u64(uint64_t v) {
    int b = 0;
    while (v != 0) { v >>= 1; ++b; }
    return b;
}

/* Bits [lo, lo+count) of `a`, count <= 32. */
static inline uint64_t tg3json__bn_bits(const tg3json__bn *a, int lo, int count) {
    int limb = lo / 32;
    int off = lo % 32;
    uint64_t v = (limb < a->len) ? (uint64_t)a->w[limb] : 0u;
    if (off + count > 32 && limb + 1 < a->len) v |= (uint64_t)a->w[limb + 1] << 32;
    v >>= off;
    if (count < 64) v &= (((uint64_t)1 << count) - 1u);
    return v;
}

/* q = floor(num / den) with den < 2^64, `num` becomes the remainder.
 * Chunked long division: `step` bits are shifted in at a time such that the
 * running remainder always fits in 64 bits, so every chunk costs one hardware
 * division.  Requires num/den < 2^54. */
static uint64_t tg3json__bn_div_rem64(tg3json__bn *num, uint64_t d) {
    uint64_t q = 0, rem = 0;
    int step = 64 - tg3json__bn_bitlen_u64(d);
    int nbits = tg3json__bn_bitlen(num);
    int pos;
    if (step > 32) step = 32;
    if (step < 1) step = 1;
    for (pos = nbits; pos > 0; pos -= step) {
        int start = pos > step ? pos - step : 0;
        int cbits = pos - start;
        uint64_t chunk = tg3json__bn_bits(num, start, cbits);
        rem = (rem << cbits) | chunk;
        q = (q << cbits) | (rem / d);
        rem = rem % d;
    }
    num->w[0] = (uint32_t)rem;
    if (d >> 32) num->w[1] = (uint32_t)(rem >> 32);  /* keep w[1] only if reachable */
    num->len = rem == 0 ? 0 : ((rem >> 32) != 0 ? 2 : 1);
    return q;
}

/* q = floor(num / den); `num` becomes the remainder.  Requires num/den < 2^54. */
static uint64_t tg3json__bn_div_rem(tg3json__bn *num, const tg3json__bn *den) {
    uint64_t q = 0;
    uint64_t d;
    int i;
    if (den->len == 0) return 0;
    if (num->len > den->len + 2) return 0; /* caller guarantees this cannot happen */
    if (den->len <= 2) {
        d = den->len == 1 ? (uint64_t)den->w[0]
                          : ((uint64_t)den->w[1] << 32) | (uint64_t)den->w[0];
        /* The chunked loop needs at least one bit of headroom, i.e. d < 2^63. */
        if (tg3json__bn_bitlen_u64(d) <= 63) {
            q = tg3json__bn_div_rem64(num, d);
            return q;
        }
    }
    for (i = 53; i >= 0; --i) {
        if (tg3json__bn_cmp_shl(num, den, i) >= 0) {
            tg3json__bn_sub_shl(num, den, i);
            q |= (uint64_t)1 << i;
        }
    }
    return q;
}

/* Round the quotient just computed: `rem` is the exact remainder of
 * num/den, `sticky` marks a nonzero tail below the kept digits. */
static uint64_t tg3json__bn_round(tg3json__bn *rem, const tg3json__bn *den,
                                  uint64_t q, int sticky,
                                  tg3json__bn *twice) {
    int c;
    int ok;
    tg3json__bn_copy(twice, rem);
    ok = tg3json__bn_shl(twice, 1);
    if (!ok) return q;
    c = tg3json__bn_cmp(twice, den);
    if (c > 0) return q + 1u;
    if (c < 0) return q;
    /* exact tie on the truncated value: a nonzero tail lies above the
     * midpoint, otherwise round half to even. */
    if (sticky || (q & 1u)) return q + 1u;
    return q;
}

static int tg3json__f64_scan(const char *start, const char *end,
                             tg3json__f64_scratch *s) {
    const char *p = start;
    uint64_t d;
    s->neg = 0;
    s->ndig = 0;
    s->sticky = 0;
    s->seen_nz = 0;
    s->exp_sign = 1;
    s->int_count = 0;
    s->lead_zeros = 0;
    s->exp_mag = 0;
    s->num.len = 0;
    s->den.len = 0;
    s->tmp.len = 0;

    if (p < end && *p == '-') { s->neg = 1; ++p; }
    if (p >= end) return 0;

    /* integer part */
    if (*p == '0') {
        s->int_count = 1;
        s->lead_zeros = 1;
        ++p;
    } else if (*p >= '1' && *p <= '9') {
        while (p < end && *p >= '0' && *p <= '9') {
            s->int_count += 1;
            if (!s->seen_nz) {
                s->seen_nz = 1;
                s->digs[s->ndig] = *p;
                ++s->ndig;
            } else if (s->ndig < TG3JSON_F64_MAX_DIGITS) {
                s->digs[s->ndig] = *p;
                ++s->ndig;
            } else if (*p != '0') {
                s->sticky = 1;
            }
            ++p;
        }
    } else {
        return 0;
    }

    /* fraction part */
    if (p < end && *p == '.') {
        ++p;
        if (p >= end || *p < '0' || *p > '9') return 0;
        while (p < end && *p >= '0' && *p <= '9') {
            if (!s->seen_nz) {
                if (*p == '0') {
                    s->lead_zeros += 1;
                } else {
                    s->seen_nz = 1;
                    s->digs[s->ndig] = *p;
                    ++s->ndig;
                }
            } else if (s->ndig < TG3JSON_F64_MAX_DIGITS) {
                s->digs[s->ndig] = *p;
                ++s->ndig;
            } else if (*p != '0') {
                s->sticky = 1;
            }
            ++p;
        }
    }

    /* exponent */
    if (p < end && (*p == 'e' || *p == 'E')) {
        ++p;
        if (p < end && (*p == '+' || *p == '-')) {
            s->exp_sign = (*p == '-') ? -1 : 1;
            ++p;
        }
        if (p >= end || *p < '0' || *p > '9') return 0;
        while (p < end && *p >= '0' && *p <= '9') {
            d = (uint64_t)(unsigned)(*p - '0');
            if (s->exp_mag < TG3JSON_F64_EXP_SAT) {
                if (s->exp_mag > (TG3JSON_F64_EXP_SAT - d) / 10u) {
                    s->exp_mag = TG3JSON_F64_EXP_SAT;
                } else {
                    s->exp_mag = s->exp_mag * 10u + d;
                }
            }
            ++p;
        }
    }
    if (p != end) return 0;
    return 1;
}

/* Leading decimal exponent (int_count - 1 - lead_zeros) + signed(exp_mag),
 * clamped to [-TG3JSON_F64_EXP_CLAMP, TG3JSON_F64_EXP_CLAMP]. */
static int tg3json__f64_dec_exp(const tg3json__f64_scratch *s) {
    int64_t base;
    uint64_t bmag;
    uint64_t emag = s->exp_mag;
    uint64_t diff;
    int64_t sum;

    base = s->int_count - 1 - s->lead_zeros;
    if (base == 0) {
        if (emag > TG3JSON_F64_EXP_CLAMP) return s->exp_sign > 0 ? TG3JSON_F64_EXP_CLAMP : -TG3JSON_F64_EXP_CLAMP;
        return s->exp_sign > 0 ? (int)emag : -(int)emag;
    }
    if (base > 0) {
        bmag = (uint64_t)base;
        if (s->exp_sign > 0) {
            if (bmag > (uint64_t)TG3JSON_F64_EXP_CLAMP) return TG3JSON_F64_EXP_CLAMP;
            if (emag > (uint64_t)TG3JSON_F64_EXP_CLAMP) return TG3JSON_F64_EXP_CLAMP;
            if (bmag > (uint64_t)TG3JSON_F64_EXP_CLAMP - emag) return TG3JSON_F64_EXP_CLAMP;
            return (int)(bmag + emag);
        }
        if (emag >= bmag) {
            diff = emag - bmag;
            if (diff > (uint64_t)TG3JSON_F64_EXP_CLAMP) return -TG3JSON_F64_EXP_CLAMP;
            return -(int)diff;
        }
        diff = bmag - emag;
        if (diff > (uint64_t)TG3JSON_F64_EXP_CLAMP) return TG3JSON_F64_EXP_CLAMP;
        return (int)diff;
    }
    bmag = (uint64_t)(-base);
    if (s->exp_sign < 0) {
        if (bmag > (uint64_t)TG3JSON_F64_EXP_CLAMP) return -TG3JSON_F64_EXP_CLAMP;
        if (emag > (uint64_t)TG3JSON_F64_EXP_CLAMP) return -TG3JSON_F64_EXP_CLAMP;
        if (bmag > (uint64_t)TG3JSON_F64_EXP_CLAMP - emag) return -TG3JSON_F64_EXP_CLAMP;
        sum = (int64_t)(bmag + emag);
        return -(int)sum;
    }
    if (emag >= bmag) {
        diff = emag - bmag;
        if (diff > (uint64_t)TG3JSON_F64_EXP_CLAMP) return TG3JSON_F64_EXP_CLAMP;
        return (int)diff;
    }
    diff = bmag - emag;
    if (diff > (uint64_t)TG3JSON_F64_EXP_CLAMP) return -TG3JSON_F64_EXP_CLAMP;
    return -(int)diff;
}

static int tg3json__f64_round(tg3json__f64_scratch *s, uint64_t *bits_out) {
    int dec_exp;
    int e10;
    int E;
    int shift;
    int la;
    int lb;
    int d;
    int i;
    int ok;
    uint64_t q;
    uint64_t bits;

    if (!s->seen_nz) {
        bits = s->neg ? ((uint64_t)1 << 63) : 0u;
        *bits_out = bits;
        return 1;
    }

    dec_exp = tg3json__f64_dec_exp(s);
    if (dec_exp > TG3JSON_F64_OVERFLOW_DECEXP) return 0;
    if (dec_exp < TG3JSON_F64_UNDERFLOW_DECEXP) {
        bits = s->neg ? ((uint64_t)1 << 63) : 0u;
        *bits_out = bits;
        return 1;
    }

    e10 = dec_exp - (s->ndig - 1);

    tg3json__bn_zero(&s->num);
    tg3json__bn_zero(&s->den);
    s->den.w[0] = 1u;
    s->den.len = 1;
    for (i = 0; i < s->ndig; ) {
        uint32_t chunk = 0;
        uint32_t scale = 1;
        int k = 0;
        while (k < 9 && i + k < s->ndig) {
            chunk = chunk * 10u + (uint32_t)(s->digs[i + k] - '0');
            scale *= 10u;
            ++k;
        }
        ok = tg3json__bn_mul_small(&s->num, scale);
        if (!ok) return 0;
        ok = tg3json__bn_add_small(&s->num, chunk);
        if (!ok) return 0;
        i += k;
    }
    if (e10 >= 0) {
        for (i = 0; i < e10; ++i) {
            ok = tg3json__bn_mul_small(&s->num, 5u);
            if (!ok) return 0;
        }
    } else {
        for (i = 0; i < -e10; ++i) {
            ok = tg3json__bn_mul_small(&s->den, 5u);
            if (!ok) return 0;
        }
    }

    la = tg3json__bn_bitlen(&s->num);
    lb = tg3json__bn_bitlen(&s->den);
    d = la - lb;
    if (d >= 0) {
        tg3json__bn_copy(&s->tmp, &s->den);
        ok = tg3json__bn_shl(&s->tmp, d);
        if (!ok) E = d - 1;
        else E = tg3json__bn_cmp(&s->num, &s->tmp) < 0 ? d - 1 : d;
    } else {
        tg3json__bn_copy(&s->tmp, &s->num);
        ok = tg3json__bn_shl(&s->tmp, -d);
        if (!ok) E = d;
        else E = tg3json__bn_cmp(&s->tmp, &s->den) < 0 ? d - 1 : d;
    }
    E += e10;
    if (E > 1023) return 0;

    if (E >= -1022) {
        shift = e10 - (E - 52);
        if (shift > 0) {
            ok = tg3json__bn_shl(&s->num, shift);
            if (!ok) return 0;
        } else if (shift < 0) {
            ok = tg3json__bn_shl(&s->den, -shift);
            if (!ok) return 0;
        }
        q = tg3json__bn_div_rem(&s->num, &s->den);
        q = tg3json__bn_round(&s->num, &s->den, q, s->sticky, &s->tmp);
        if (q == ((uint64_t)1 << 53)) {
            q >>= 1;
            E += 1;
            if (E > 1023) return 0;
        }
        bits = ((uint64_t)(uint32_t)(E + 1023) << 52) | (q & 0xfffffffffffffULL);
    } else {
        shift = e10 + 1074;
        if (shift > 0) {
            ok = tg3json__bn_shl(&s->num, shift);
            if (!ok) return 0;
        } else if (shift < 0) {
            ok = tg3json__bn_shl(&s->den, -shift);
            if (!ok) return 0;
        }
        q = tg3json__bn_div_rem(&s->num, &s->den);
        q = tg3json__bn_round(&s->num, &s->den, q, s->sticky, &s->tmp);
        if (q == 0) {
            bits = s->neg ? ((uint64_t)1 << 63) : 0u;
            *bits_out = bits;
            return 1;
        }
        if (q >= ((uint64_t)1 << 52)) bits = (uint64_t)1 << 52;
        else bits = q;
    }
    if (s->neg) bits |= (uint64_t)1 << 63;
    *bits_out = bits;
    return 1;
}

static int tg3json__parse_f64_c(const char *start, const char *end,
                                double *out, tg3json__f64_scratch *s) {
    int ok;
    ok = tg3json__f64_scan(start, end, s);
    if (!ok) return 0;
    ok = tg3json__f64_round(s, &s->exp_mag);
    if (!ok) return 0;
    *out = tg3json__double_from_bits(s->exp_mag);
    return 1;
}
#if !TG3JSON_USE_STDLIB_FPCONV
static char *tg3json__write_exp(char *p, int exp10) {
    size_t k = 0;
    size_t n;
    p[k] = 'e';
    k = k + 1;
    if (exp10 < 0) {
        p[k] = '-';
        k = k + 1;
        exp10 = -exp10;
    }
    n = tg3json__utoa((uint64_t)exp10, &p[k]);
    return &p[k + n];
}

static char *tg3json__format_decimal_digits(char *out, const char *digits,
                                            int ndigits, int dec_exp,
                                            int negative) {
    size_t k = 0;
    int i;
    char *end;
    int output_exp = dec_exp + ndigits - 1;
    if (negative) {
        out[k] = '-';
        k = k + 1;
    }
    if (output_exp < -4 || output_exp >= 16) {
        out[k] = digits[0];
        k = k + 1;
        if (ndigits > 1) {
            out[k] = '.';
            k = k + 1;
            for (i = 1; i < ndigits; ++i) {
                out[k] = digits[i];
                k = k + 1;
            }
        }
        end = tg3json__write_exp(&out[k], output_exp);
        return end;
    }
    if (dec_exp >= 0) {
        for (i = 0; i < ndigits; ++i) {
            out[k] = digits[i];
            k = k + 1;
        }
        for (i = 0; i < dec_exp; ++i) {
            out[k] = '0';
            k = k + 1;
        }
        return &out[k];
    }
    if (dec_exp + ndigits > 0) {
        int int_digits = dec_exp + ndigits;
        for (i = 0; i < int_digits; ++i) {
            out[k] = digits[i];
            k = k + 1;
        }
        out[k] = '.';
        k = k + 1;
        for (; i < ndigits; ++i) {
            out[k] = digits[i];
            k = k + 1;
        }
        return &out[k];
    }
    out[k] = '0';
    k = k + 1;
    out[k] = '.';
    k = k + 1;
    for (i = 0; i < -(dec_exp + ndigits); ++i) {
        out[k] = '0';
        k = k + 1;
    }
    for (i = 0; i < ndigits; ++i) {
        out[k] = digits[i];
        k = k + 1;
    }
    return &out[k];
}
#endif  /* !TG3JSON_USE_STDLIB_FPCONV */

static int tg3json__same_f64(double a, double b) {
    return tg3json__double_bits(a) == tg3json__double_bits(b);
}

#if TG3JSON_USE_STDLIB_FPCONV
/* Replace a locale-specific decimal separator (e.g. ',') with the JSON '.'. */
static void tg3json__normalize_decimal_point(char *s) {
    char *p = s;
    while (*p) {
        if (*p == ',') { *p = '.'; return; }
        if (*p == '.' || *p == 'e' || *p == 'E' || *p == 'n' || *p == 'N' ||
            *p == 'i' || *p == 'I') {
            return;
        }
        ++p;
    }
}

static void tg3json__normalize_exponent(char *s) {
    char *e = s;
    char *dst;
    int neg = 0;
    while (*e && *e != 'e' && *e != 'E') ++e;
    if (!*e) return;
    *e++ = 'e';
    dst = e;
    if (*e == '+' || *e == '-') {
        neg = (*e == '-');
        ++e;
    }
    while (*e == '0') ++e;
    if (neg) *dst++ = '-';
    if (!*e) {
        *dst++ = '0';
    } else {
        while (*e) *dst++ = *e++;
    }
    *dst = '\0';
}

static void tg3json__expand_short_plain_decimal(char *s) {
    char *p = s;
    char *e;
    char digits[32];
    char out[96];
    int negative = 0;
    int ndigits = 0;
    int int_digits = 0;
    int exp10 = 0;
    int new_point;
    int i;
    char *q = out;

    if (*p == '-') {
        negative = 1;
        ++p;
    }
    e = p;
    while (*e && *e != 'e') ++e;
    if (!*e) return;
    for (; p < e; ++p) {
        if (*p == '.') {
            int_digits = ndigits;
        } else {
            if (ndigits < (int)(sizeof(digits) - 1)) digits[ndigits++] = *p;
        }
    }
    if (int_digits == 0) int_digits = ndigits;
    ++e;
    if (*e == '-') {
        int sign = -1;
        ++e;
        while (*e >= '0' && *e <= '9') exp10 = exp10 * 10 + (*e++ - '0');
        exp10 *= sign;
    } else {
        while (*e >= '0' && *e <= '9') exp10 = exp10 * 10 + (*e++ - '0');
    }
    if (exp10 < -4 || exp10 >= 16) return;

    new_point = int_digits + exp10;
    if (negative) *q++ = '-';
    if (new_point <= 0) {
        *q++ = '0';
        *q++ = '.';
        for (i = 0; i < -new_point; ++i) *q++ = '0';
        for (i = 0; i < ndigits; ++i) *q++ = digits[i];
    } else if (new_point >= ndigits) {
        for (i = 0; i < ndigits; ++i) *q++ = digits[i];
        for (i = ndigits; i < new_point; ++i) *q++ = '0';
    } else {
        for (i = 0; i < new_point; ++i) *q++ = digits[i];
        *q++ = '.';
        for (; i < ndigits; ++i) *q++ = digits[i];
    }
    *q = '\0';
    if (q > out) {
        char *dot = out;
        while (*dot && *dot != '.') ++dot;
        if (*dot == '.') {
            char *end = q - 1;
            while (end > dot && *end == '0') *end-- = '\0';
            if (end == dot) *end = '\0';
        }
    }
    TINYGLTF_JSON_MEMCPY(s, out, (size_t)(TINYGLTF_JSON_STRLEN(out) + 1));
}
#endif

/* Write a non-finite or exact zero/one token (without NUL terminator) at
 * `buf` and return its byte length, or return 0 without touching `buf`
 * when the value needs ordinary decimal formatting. */
static size_t tg3json__dtoa_special_bits(uint64_t bits, char *buf) {
    int negative = (int)(bits >> 63);
    uint64_t abits = bits & 0x7fffffffffffffffULL;
    if (tg3json__is_nan_bits(bits)) {
        buf[0] = 'n'; buf[1] = 'a'; buf[2] = 'n';
        return 3;
    }
    if (tg3json__is_inf_bits(bits)) {
        if (negative) {
            buf[0] = '-'; buf[1] = 'i'; buf[2] = 'n'; buf[3] = 'f';
            return 4;
        }
        buf[0] = 'i'; buf[1] = 'n'; buf[2] = 'f';
        return 3;
    }
    if (abits == 0) {
        /* Preserve the sign of negative zero ("-0.0" keeps it a JSON real so
         * that a write/read cycle returns the same bits). */
        if (negative) {
            buf[0] = '-'; buf[1] = '0'; buf[2] = '.'; buf[3] = '0';
            return 4;
        }
        buf[0] = '0';
        return 1;
    }
    if (bits == 0x3ff0000000000000ULL) {
        buf[0] = '1';
        return 1;
    }
    if (bits == 0xbff0000000000000ULL) {
        buf[0] = '-'; buf[1] = '1';
        return 2;
    }
    return 0;
}

static char *tg3json__dtoa_c(double value, char *buf) {
    tg3json__f64_scratch scratch;
    uint64_t bits = tg3json__double_bits(value);
    size_t special_len = tg3json__dtoa_special_bits(bits, buf);
#if !TG3JSON_USE_STDLIB_FPCONV
    int negative = (int)(bits >> 63);
    long double x;
    int dec_e = 0;
    char digits[24];
    int ndigits = 17;
    int i;
    char best[80];
    size_t best_len;
#endif

    if (special_len != 0) {
        return buf + special_len;
    }

#if TG3JSON_USE_STDLIB_FPCONV
    {
        int precision;
        char candidate[96];
        char shortest[96];
        shortest[0] = '\0';
        for (precision = 1; precision <= 17; ++precision) {
            char fmt[8];
            double parsed = 0.0;
            int n;
            n = snprintf(fmt, sizeof(fmt), "%%.%dg", precision);
            if (n <= 0 || n >= (int)sizeof(fmt)) continue;
            n = snprintf(candidate, sizeof(candidate), fmt, value);
            if (n <= 0 || n >= (int)sizeof(candidate)) continue;
            tg3json__normalize_decimal_point(candidate);
            tg3json__normalize_exponent(candidate);
            tg3json__expand_short_plain_decimal(candidate);
            if (tg3json__parse_f64_c(candidate, candidate + TINYGLTF_JSON_STRLEN(candidate), &parsed, &scratch) &&
                tg3json__same_f64(parsed, value)) {
                TINYGLTF_JSON_MEMCPY(shortest, candidate, TINYGLTF_JSON_STRLEN(candidate) + 1);
                break;
            }
        }
        if (!shortest[0]) {
            int n = snprintf(shortest, sizeof(shortest), "%.17g", value);
            if (n <= 0 || n >= (int)sizeof(shortest)) return buf;
            tg3json__normalize_decimal_point(shortest);
            tg3json__normalize_exponent(shortest);
            tg3json__expand_short_plain_decimal(shortest);
        }
        TINYGLTF_JSON_MEMCPY(buf, shortest, TINYGLTF_JSON_STRLEN(shortest));
        return buf + TINYGLTF_JSON_STRLEN(shortest);
    }
#else

    x = negative ? -(long double)value : (long double)value;
    while (x >= 1.0e16L) {
        x *= 1.0e-16L;
        dec_e += 16;
    }
    while (x >= 10.0L) {
        x *= 0.1L;
        ++dec_e;
    }
    while (x < 1.0L) {
        x *= 10.0L;
        --dec_e;
    }
    for (i = 0; i < 18; ++i) {
        int d = (int)x;
        if (d < 0) d = 0;
        if (d > 9) d = 9;
        digits[i] = (char)('0' + d);
        x = (x - (long double)d) * 10.0L;
    }
    if (digits[17] >= '5') {
        int carry = 1;
        for (i = 16; i >= 0 && carry; --i) {
            if (digits[i] == '9') {
                digits[i] = '0';
            } else {
                digits[i]++;
                carry = 0;
            }
        }
        if (carry) {
            digits[0] = '1';
            for (i = 1; i < 17; ++i) digits[i] = '0';
            ++dec_e;
        }
    }
    while (ndigits > 1 && digits[ndigits - 1] == '0') --ndigits;

    {
        char *end = tg3json__format_decimal_digits(best, digits, ndigits,
                                                   dec_e - ndigits + 1,
                                                   negative);
        *end = '\0';
        best_len = (size_t)(end - best);
    }
    /* Long double arithmetic is not exact on every target: verify that the
     * 17-digit estimate really round-trips and fall back to the 18-digit form
     * if it does not (18 digits identify a double even with a 1-unit error). */
    {
        double parsed = 0.0;
        if (!(tg3json__parse_f64_c(best, best + best_len, &parsed, &scratch) &&
              tg3json__same_f64(parsed, value))) {
            char *end = tg3json__format_decimal_digits(best, digits, 18,
                                                       dec_e - 18 + 1, negative);
            *end = '\0';
            best_len = (size_t)(end - best);
            ndigits = 18;
        }
    }
    for (i = ndigits - 1; i >= 1; --i) {
        char candidate[80];
        char *end;
        double parsed = 0.0;
        end = tg3json__format_decimal_digits(candidate, digits, i,
                                             dec_e - i + 1, negative);
        *end = '\0';
        if (tg3json__parse_f64_c(candidate, end, &parsed, &scratch) &&
            tg3json__same_f64(parsed, value)) {
            TINYGLTF_JSON_MEMCPY(best, candidate, (size_t)(end - candidate) + 1);
            best_len = (size_t)(end - candidate);
        } else {
            break;
        }
    }
    TINYGLTF_JSON_MEMCPY(buf, best, best_len);
    return buf + best_len;
#endif
}

typedef struct tg3json__parser {
    const char *cur;
    const char *end;
    const char *error;
    size_t depth_limit;
    size_t memory_budget;
    size_t max_single_alloc;
    size_t max_string_length;
    size_t allocated;
    int parse_float32;
    /* String-literal scratch buffer (owned by tg3json__parse_string_raw
     * while it runs; handed to the caller on success). */
    char *sbuf;
    size_t slen;
    size_t scap;
    /* Scratch for tg3json__hex4 results while decoding \u escapes. */
    uint32_t ucp;
} tg3json__parser;

typedef struct tg3json__buffer {
    tg3json__parser *parser;
    char *data;
    size_t len;
    size_t cap;
} tg3json__buffer;

static void tg3json__init_value(tg3json_value *value) {
    if (!value) return;
    value->type = TG3JSON_NULL;
    value->u.string.ptr = NULL;
    value->u.string.len = 0;
}

static void tg3json__copy_value_raw(tg3json_value *dst, const tg3json_value *src) {
    TINYGLTF_JSON_MEMCPY(dst, src, sizeof(*dst));
}

static void *tg3json__mem_alloc(size_t size);
static void tg3json__mem_free_any(void *ptr);

static char *tg3json__strndup_local(const char *src, size_t len) {
    char *dst;
    dst = (char *)tg3json__mem_alloc(len + 1);
    if (!dst) return NULL;
    if (len > 0) TINYGLTF_JSON_MEMCPY(dst, src, len);
    dst[len] = '\0';
    return dst;
}

/* The string lexer's allocator boundary. The formal model (formal/) treats
 * these two as its alloc/free primitives; free is told the block's size. */
static void *tg3json__mem_alloc(size_t size) {
    return TINYGLTF_JSON_MALLOC(size);
}

static void tg3json__mem_free(void *ptr, size_t size) {
    (void)size;
    TINYGLTF_JSON_FREE(ptr);
}

static void tg3json__mem_free_any(void *ptr) {
    if (!ptr) return;
    TINYGLTF_JSON_FREE(ptr);
}

static void *tg3json__parser_alloc(tg3json__parser *parser, size_t size) {
    void *ptr;
    if (!parser) return NULL;
    if (parser->max_single_alloc && size > parser->max_single_alloc) return NULL;
    if (parser->memory_budget &&
        (size > parser->memory_budget || parser->allocated > parser->memory_budget - size)) {
        return NULL;
    }
    ptr = tg3json__mem_alloc(size);
    if (!ptr) return NULL;
    parser->allocated += size;
    return ptr;
}

static size_t tg3json__grow_cap(size_t cap, size_t needed) {
    size_t new_cap;
    new_cap = (cap > 0) ? cap : 8;
    while (new_cap < needed) {
        if (new_cap > ((size_t)-1) / 2) {
            new_cap = needed;
            break;
        }
        new_cap *= 2;
    }
    return new_cap;
}

static void *tg3json__grow_parser(tg3json__parser *parser, void *old_ptr,
                                  size_t old_bytes, size_t new_bytes) {
    void *new_ptr;
    size_t delta;
    delta = (new_bytes > old_bytes) ? (new_bytes - old_bytes) : 0;
    if (parser) {
        if (parser->max_single_alloc && new_bytes > parser->max_single_alloc) return NULL;
        if (parser->memory_budget && delta > 0 &&
            (delta > parser->memory_budget ||
             parser->allocated > parser->memory_budget - delta)) {
            return NULL;
        }
    }
    new_ptr = tg3json__mem_alloc(new_bytes);
    if (!new_ptr) return NULL;
    if (old_ptr && old_bytes > 0) TINYGLTF_JSON_MEMCPY(new_ptr, old_ptr, old_bytes);
    if (old_ptr) tg3json__mem_free(old_ptr, old_bytes);
    if (parser && delta > 0) parser->allocated += delta;
    return new_ptr;
}

static int tg3json__reserve_bytes(void **ptr, size_t elem_size,
                                  size_t needed, size_t capacity) {
    void *old_ptr;
    void *new_ptr;
    size_t old_bytes;
    size_t new_bytes;
    size_t new_cap;

    if (needed <= capacity) return 1;
    new_cap = tg3json__grow_cap(capacity, needed);
    if (elem_size != 0 && new_cap > ((size_t)-1) / elem_size) return 0;
    old_ptr = *ptr;
    old_bytes = elem_size * capacity;
    new_bytes = elem_size * new_cap;
    new_ptr = tg3json__mem_alloc(new_bytes);
    if (!new_ptr) return 0;
    if (old_ptr && old_bytes > 0) TINYGLTF_JSON_MEMCPY(new_ptr, old_ptr, old_bytes);
    if (old_ptr) tg3json__mem_free_any(old_ptr);
    *ptr = new_ptr;
    return 1;
}

static int tg3json__reserve_bytes_parser(tg3json__parser *parser, void **ptr,
                                         size_t elem_size, size_t needed,
                                         size_t *capacity) {
    void *old_ptr;
    void *new_ptr;
    size_t new_cap;
    size_t old_bytes;
    size_t new_bytes;

    if (needed <= *capacity) return 1;
    new_cap = tg3json__grow_cap(*capacity, needed);
    if (elem_size != 0 && new_cap > ((size_t)-1) / elem_size) return 0;
    old_ptr = *ptr;
    old_bytes = elem_size * (*capacity);
    new_bytes = elem_size * new_cap;
    if (parser) {
        size_t delta = (new_bytes > old_bytes) ? (new_bytes - old_bytes) : 0;
        if (parser->max_single_alloc && new_bytes > parser->max_single_alloc) return 0;
        if (parser->memory_budget && delta > 0 &&
            (delta > parser->memory_budget ||
             parser->allocated > parser->memory_budget - delta)) {
            return 0;
        }
    }
    new_ptr = tg3json__mem_alloc(new_bytes);
    if (!new_ptr) return 0;
    if (old_ptr && old_bytes > 0) TINYGLTF_JSON_MEMCPY(new_ptr, old_ptr, old_bytes);
    if (old_ptr) tg3json__mem_free_any(old_ptr);
    if (parser && new_bytes > old_bytes) parser->allocated += new_bytes - old_bytes;
    *ptr = new_ptr;
    *capacity = new_cap;
    return 1;
}

static const char *tg3json__skip_ws(const char *p, const char *end) {
    while (p < end) {
        unsigned char c = (unsigned char)*p;
        if (c != ' ' && c != '\n' && c != '\r' && c != '\t') break;
        ++p;
    }
    return p;
}

static void tg3json__set_error(tg3json__parser *parser, const char *pos) {
    if (!parser->error) parser->error = pos;
}

static int tg3json__buf_append(tg3json__buffer *buf, const char *src, size_t len) {
    int ok;
    if (len == 0) return 1;
    ok = tg3json__reserve_bytes_parser(buf->parser, (void **)&buf->data, 1,
                                       buf->len + len + 1, &buf->cap);
    if (!ok) {
        return 0;
    }
    TINYGLTF_JSON_MEMCPY(&buf->data[buf->len], src, len);
    buf->len += len;
    buf->data[buf->len] = '\0';
    return 1;
}

static int tg3json__buf_putc(tg3json__buffer *buf, char c) {
    int ok;
    ok = tg3json__reserve_bytes_parser(buf->parser, (void **)&buf->data, 1,
                                       buf->len + 2, &buf->cap);
    if (!ok) {
        return 0;
    }
    buf->data[buf->len] = c;
    buf->len += 1;
    buf->data[buf->len] = '\0';
    return 1;
}

static int tg3json__hex4(const char *p, uint32_t *out) {
    uint32_t value = 0;
    size_t i;
    for (i = 0; i < 4; ++i) {
        unsigned char c = (unsigned char)p[i];
        value <<= 4;
        if (c >= '0' && c <= '9') value |= (uint32_t)(c - '0');
        else if (c >= 'a' && c <= 'f') value |= (uint32_t)(10 + c - 'a');
        else if (c >= 'A' && c <= 'F') value |= (uint32_t)(10 + c - 'A');
        else return 0;
    }
    *out = value;
    return 1;
}

/* Grow the string scratch buffer to at least `needed` bytes. Same capacity
 * policy and budget accounting as tg3json__reserve_bytes_parser. */
static int tg3json__sbuf_reserve(tg3json__parser *parser, size_t needed) {
    char *data;
    size_t new_cap;
    size_t delta;
    if (needed <= parser->scap) return 1;
    new_cap = (parser->scap > 0) ? parser->scap : 8;
    while (new_cap < needed) {
        if (new_cap > ((size_t)-1) / 2) {
            new_cap = needed;
            break;
        }
        new_cap *= 2;
    }
    delta = new_cap - parser->scap;
    if (parser->max_single_alloc && new_cap > parser->max_single_alloc) return 0;
    if (parser->memory_budget &&
        (delta > parser->memory_budget ||
         parser->allocated > parser->memory_budget - delta)) {
        return 0;
    }
    data = (char *)tg3json__mem_alloc(new_cap);
    if (!data) return 0;
    if (parser->slen > 0) TINYGLTF_JSON_MEMCPY(data, parser->sbuf, parser->slen);
    if (parser->sbuf) tg3json__mem_free(parser->sbuf, parser->scap);
    parser->allocated += delta;
    parser->sbuf = data;
    parser->scap = new_cap;
    return 1;
}

/* The string-lexer helpers below call each other only as `ok = f(...);`
 * statements: the formal model (formal/) treats calls inside expressions as
 * read-only. */
static int tg3json__sbuf_append(tg3json__parser *parser, const char *src, size_t len) {
    int ok;
    if (len == 0) return 1;
    ok = tg3json__sbuf_reserve(parser, parser->slen + len + 1);
    if (!ok) return 0;
    TINYGLTF_JSON_MEMCPY(&parser->sbuf[parser->slen], src, len);
    parser->slen += len;
    parser->sbuf[parser->slen] = '\0';
    return 1;
}

/* Append the first `n` (1..4) of the bytes b0..b3. */
static int tg3json__sbuf_put(tg3json__parser *parser, uint32_t b0, uint32_t b1,
                             uint32_t b2, uint32_t b3, size_t n) {
    int ok;
    ok = tg3json__sbuf_reserve(parser, parser->slen + n + 1);
    if (!ok) return 0;
    parser->sbuf[parser->slen] = (char)(unsigned char)b0;
    if (n > 1) parser->sbuf[parser->slen + 1] = (char)(unsigned char)b1;
    if (n > 2) parser->sbuf[parser->slen + 2] = (char)(unsigned char)b2;
    if (n > 3) parser->sbuf[parser->slen + 3] = (char)(unsigned char)b3;
    parser->slen += n;
    parser->sbuf[parser->slen] = '\0';
    return 1;
}

static int tg3json__sbuf_utf8(tg3json__parser *parser, uint32_t cp) {
    int ok;
    if (cp <= 0x7Fu) {
        ok = tg3json__sbuf_put(parser, cp, 0, 0, 0, 1);
    } else if (cp <= 0x7FFu) {
        ok = tg3json__sbuf_put(parser, 0xC0u | ((cp >> 6) & 0x1Fu), 0x80u | (cp & 0x3Fu),
                               0, 0, 2);
    } else if (cp <= 0xFFFFu) {
        ok = tg3json__sbuf_put(parser, 0xE0u | ((cp >> 12) & 0x0Fu),
                               0x80u | ((cp >> 6) & 0x3Fu), 0x80u | (cp & 0x3Fu), 0, 3);
    } else if (cp <= 0x10FFFFu) {
        ok = tg3json__sbuf_put(parser, 0xF0u | ((cp >> 18) & 0x07u),
                               0x80u | ((cp >> 12) & 0x3Fu), 0x80u | ((cp >> 6) & 0x3Fu),
                               0x80u | (cp & 0x3Fu), 4);
    } else {
        ok = 0;
    }
    return ok;
}

/* Decode the escape whose letter is at parser->cur (cur < end), leaving cur
 * on its last byte. 0 on a malformed escape (RFC 8259: unknown letter, bad
 * or truncated \\uXXXX, unpaired surrogate) or out of memory. */
static int tg3json__str_escape(tg3json__parser *parser) {
    unsigned char e = (unsigned char)*parser->cur;
    uint32_t b;
    uint32_t cp;
    int ok;
    if (e == '"' || e == '\\' || e == '/') b = e;
    else if (e == 'b') b = 0x08u;
    else if (e == 'f') b = 0x0Cu;
    else if (e == 'n') b = 0x0Au;
    else if (e == 'r') b = 0x0Du;
    else if (e == 't') b = 0x09u;
    else if (e == 'u') b = 0x100u;
    else return 0;
    if (b != 0x100u) {
        ok = tg3json__sbuf_put(parser, b, 0, 0, 0, 1);
        return ok;
    }
    if ((size_t)(parser->end - parser->cur) < 5) return 0;
    ok = tg3json__hex4(&parser->cur[1], &parser->ucp);
    if (!ok) return 0;
    cp = parser->ucp;
    if (cp >= 0xDC00u && cp <= 0xDFFFu) return 0;
    if (cp >= 0xD800u && cp <= 0xDBFFu) {
        if ((size_t)(parser->end - parser->cur) < 11) return 0;
        if (parser->cur[5] != '\\' || parser->cur[6] != 'u') return 0;
        ok = tg3json__hex4(&parser->cur[7], &parser->ucp);
        if (!ok) return 0;
        if (parser->ucp < 0xDC00u || parser->ucp > 0xDFFFu) return 0;
        cp = 0x10000u + (((cp - 0xD800u) << 10) | (parser->ucp - 0xDC00u));
        parser->cur = &parser->cur[6];
    }
    parser->cur = &parser->cur[4];
    ok = tg3json__sbuf_utf8(parser, cp);
    return ok;
}

/* Failure exit of tg3json__parse_string_raw: record the position and drop
 * the scratch buffer. */
static void tg3json__str_fail(tg3json__parser *parser) {
    tg3json__set_error(parser, parser->cur);
    if (parser->sbuf) tg3json__mem_free(parser->sbuf, parser->scap);
    parser->sbuf = NULL;
    parser->slen = 0;
    parser->scap = 0;
}

static int tg3json__parse_string_raw(tg3json__parser *parser,
                                     char **out_str, size_t *out_len) {
    const char *start;
    int ok;
    parser->sbuf = NULL;
    parser->slen = 0;
    parser->scap = 0;

    if (parser->cur >= parser->end || *parser->cur != '"') {
        tg3json__set_error(parser, parser->cur);
        return 0;
    }

    parser->cur = &parser->cur[1];
    start = parser->cur;
    while (parser->cur < parser->end) {
        unsigned char c = (unsigned char)*parser->cur;
        if (c == '"' || c == '\\') {
            size_t pending = (size_t)(parser->cur - start);
            if (parser->max_string_length &&
                parser->slen + pending > parser->max_string_length) {
                tg3json__str_fail(parser);
                return 0;
            }
            ok = tg3json__sbuf_append(parser, start, pending);
            if (!ok) {
                tg3json__str_fail(parser);
                return 0;
            }
            parser->cur = &parser->cur[1];
            if (c == '"') {
                *out_str = parser->sbuf;
                *out_len = parser->slen;
                parser->sbuf = NULL;
                parser->slen = 0;
                parser->scap = 0;
                return 1;
            }
            if (parser->cur >= parser->end) {
                tg3json__str_fail(parser);
                return 0;
            }
            ok = tg3json__str_escape(parser);
            if (!ok) {
                tg3json__str_fail(parser);
                return 0;
            }
            parser->cur = &parser->cur[1];
            start = parser->cur;
            continue;
        }
        if (c < 0x20u) {
            tg3json__str_fail(parser);
            return 0;
        }
        parser->cur = &parser->cur[1];
    }
    tg3json__str_fail(parser);
    return 0;
}

static int tg3json__parse_value(tg3json__parser *parser, size_t depth,
                                tg3json_value *out_value,
                                tg3json__f64_scratch *f64);

static int tg3json__parse_int64_span(const char *start, const char *end,
                                     int64_t *out) {
    const char *p = start;
    uint64_t value = 0;
    uint64_t limit = (uint64_t)INT64_MAX;
    int neg = 0;
    if (p < end && *p == '-') {
        neg = 1;
        limit += 1u;
        ++p;
    }
    if (p >= end) return 0;
    while (p < end) {
        unsigned digit = (unsigned)(*p - '0');
        if (digit > 9u) return 0;
        if (value > (limit - digit) / 10u) return 0;
        value = value * 10u + (uint64_t)digit;
        ++p;
    }
    if (neg) {
        if (value == ((uint64_t)INT64_MAX + 1u)) {
            *out = INT64_MIN;
        } else {
            *out = -(int64_t)value;
        }
    } else {
        *out = (int64_t)value;
    }
    return 1;
}

static int tg3json__parse_array(tg3json__parser *parser, size_t depth,
                                tg3json_value *out_value,
                                tg3json__f64_scratch *f64) {
    tg3json_value *items = NULL;
    tg3json_value *new_items;
    size_t count = 0;
    size_t cap = 0;
    size_t new_cap;
    size_t old_bytes;
    size_t new_bytes;
    const char *p;
    int ok;
    int success = 0;

    ++parser->cur;
    p = tg3json__skip_ws(parser->cur, parser->end);
    parser->cur = p;
    if (parser->cur < parser->end && *parser->cur == ']') {
        ++parser->cur;
        out_value->type = TG3JSON_ARRAY;
        out_value->u.array.items = NULL;
        out_value->u.array.count = 0;
        return 1;
    }

    while (parser->cur < parser->end) {
        if (count + 1 > cap) {
            new_cap = tg3json__grow_cap(cap, count + 1);
            if (new_cap > ((size_t)-1) / sizeof(*items)) break;
            old_bytes = sizeof(*items) * cap;
            new_bytes = sizeof(*items) * new_cap;
            new_items = (tg3json_value *)tg3json__grow_parser(parser, (void *)items,
                                                              old_bytes, new_bytes);
            if (!new_items) break;
            items = new_items;
            cap = new_cap;
        }
        tg3json__init_value(&items[count]);
        ok = tg3json__parse_value(parser, depth + 1, &items[count], f64);
        if (!ok) {
            tg3json_value_free(&items[count]);
            break;
        }
        ++count;
        p = tg3json__skip_ws(parser->cur, parser->end);
        parser->cur = p;
        if (parser->cur >= parser->end) break;
        if (*parser->cur == ',') {
            ++parser->cur;
            p = tg3json__skip_ws(parser->cur, parser->end);
            parser->cur = p;
            continue;
        }
        if (*parser->cur == ']') {
            ++parser->cur;
            success = 1;
            break;
        }
        break;
    }

    if (success) {
        out_value->type = TG3JSON_ARRAY;
        out_value->u.array.items = items;
        out_value->u.array.count = count;
        return 1;
    }
    while (count > 0) {
        --count;
        tg3json_value_free(&items[count]);
    }
    if (items) tg3json__mem_free_any(items);
    tg3json__set_error(parser, parser->cur);
    return 0;
}

static int tg3json__parse_object(tg3json__parser *parser, size_t depth,
                                 tg3json_value *out_value,
                                 tg3json__f64_scratch *f64) {
    tg3json_object_entry *items = NULL;
    tg3json_object_entry *new_items;
    tg3json_value *new_value;
    size_t count = 0;
    size_t cap = 0;
    size_t new_cap;
    size_t old_bytes;
    size_t new_bytes;
    const char *p;
    int ok;
    int success = 0;

    ++parser->cur;
    p = tg3json__skip_ws(parser->cur, parser->end);
    parser->cur = p;
    if (parser->cur < parser->end && *parser->cur == '}') {
        ++parser->cur;
        out_value->type = TG3JSON_OBJECT;
        out_value->u.object.items = NULL;
        out_value->u.object.count = 0;
        return 1;
    }

    while (parser->cur < parser->end) {
        if (count + 1 > cap) {
            new_cap = tg3json__grow_cap(cap, count + 1);
            if (new_cap > ((size_t)-1) / sizeof(*items)) break;
            old_bytes = sizeof(*items) * cap;
            new_bytes = sizeof(*items) * new_cap;
            new_items = (tg3json_object_entry *)tg3json__grow_parser(
                parser, (void *)items, old_bytes, new_bytes);
            if (!new_items) break;
            items = new_items;
            cap = new_cap;
        }
        items[count].key = NULL;
        items[count].key_len = 0;
        items[count].value = NULL;
        ok = tg3json__parse_string_raw(parser, &items[count].key,
                                       &items[count].key_len);
        if (!ok) break;
        p = tg3json__skip_ws(parser->cur, parser->end);
        parser->cur = p;
        if (parser->cur >= parser->end || *parser->cur != ':') {
            tg3json__mem_free_any(items[count].key);
            break;
        }
        ++parser->cur;
        p = tg3json__skip_ws(parser->cur, parser->end);
        parser->cur = p;
        new_value = (tg3json_value *)tg3json__parser_alloc(
            parser, sizeof(tg3json_value));
        items[count].value = new_value;
        if (!new_value) {
            tg3json__mem_free_any(items[count].key);
            break;
        }
        tg3json__init_value(items[count].value);
        ok = tg3json__parse_value(parser, depth + 1, items[count].value, f64);
        if (!ok) {
            tg3json__mem_free_any(items[count].key);
            tg3json_value_free(items[count].value);
            tg3json__mem_free_any(items[count].value);
            break;
        }
        ++count;
        p = tg3json__skip_ws(parser->cur, parser->end);
        parser->cur = p;
        if (parser->cur >= parser->end) break;
        if (*parser->cur == ',') {
            ++parser->cur;
            p = tg3json__skip_ws(parser->cur, parser->end);
            parser->cur = p;
            continue;
        }
        if (*parser->cur == '}') {
            ++parser->cur;
            success = 1;
            break;
        }
        break;
    }

    if (success) {
        out_value->type = TG3JSON_OBJECT;
        out_value->u.object.items = items;
        out_value->u.object.count = count;
        return 1;
    }
    while (count > 0) {
        --count;
        tg3json__mem_free_any(items[count].key);
        if (items[count].value) {
            tg3json_value_free(items[count].value);
            tg3json__mem_free_any(items[count].value);
        }
    }
    if (items) tg3json__mem_free_any(items);
    tg3json__set_error(parser, parser->cur);
    return 0;
}

static int tg3json__parse_number(tg3json__parser *parser, tg3json_value *out_value,
                                 tg3json__f64_scratch *f64) {
    const char *start = parser->cur;
    const char *p = parser->cur;
    int is_real = 0;
    int ok;

    if (p < parser->end && *p == '-') ++p;
    if (p >= parser->end) {
        tg3json__set_error(parser, parser->cur);
        return 0;
    }
    if (*p == '0') {
        ++p;
    } else if (*p >= '1' && *p <= '9') {
        ++p;
        while (p < parser->end && *p >= '0' && *p <= '9') ++p;
    } else {
        tg3json__set_error(parser, parser->cur);
        return 0;
    }
    if (p < parser->end && *p == '.') {
        is_real = 1;
        ++p;
        if (p >= parser->end || *p < '0' || *p > '9') {
            tg3json__set_error(parser, parser->cur);
            return 0;
        }
        while (p < parser->end && *p >= '0' && *p <= '9') ++p;
    }
    if (p < parser->end && (*p == 'e' || *p == 'E')) {
        is_real = 1;
        ++p;
        if (p < parser->end && (*p == '+' || *p == '-')) ++p;
        if (p >= parser->end || *p < '0' || *p > '9') {
            tg3json__set_error(parser, parser->cur);
            return 0;
        }
        while (p < parser->end && *p >= '0' && *p <= '9') ++p;
    }

    if (!is_real) {
        ok = tg3json__parse_int64_span(start, p, &out_value->u.integer);
        if (ok) {
            out_value->type = TG3JSON_INT;
            parser->cur = p;
            return 1;
        }
    }

    ok = tg3json__parse_f64_c(start, p, &out_value->u.real, f64);
    if (!ok) {
        tg3json__set_error(parser, parser->cur);
        return 0;
    }
    if (parser->parse_float32) {
        out_value->u.real = tg3json__double_from_bits(
            tg3json__f64_to_f32_widen_bits(tg3json__double_bits(out_value->u.real)));
    }
    out_value->type = TG3JSON_REAL;
    parser->cur = p;
    return 1;
}

static int tg3json__parse_value(tg3json__parser *parser, size_t depth,
                                tg3json_value *out_value,
                                tg3json__f64_scratch *f64) {
    const char *p;
    unsigned char c;
    int ok;

    if (parser->depth_limit && depth > parser->depth_limit) {
        tg3json__set_error(parser, parser->cur);
        return 0;
    }

    p = tg3json__skip_ws(parser->cur, parser->end);
    parser->cur = p;
    if (parser->cur >= parser->end) {
        tg3json__set_error(parser, parser->cur);
        return 0;
    }

    c = (unsigned char)*parser->cur;
    if (c == '[') {
        ok = tg3json__parse_array(parser, depth, out_value, f64);
        return ok;
    }
    if (c == '{') {
        ok = tg3json__parse_object(parser, depth, out_value, f64);
        return ok;
    }
    if (c == '"') {
        ok = tg3json__parse_string_raw(parser, &out_value->u.string.ptr,
                                       &out_value->u.string.len);
        if (!ok) return 0;
        out_value->type = TG3JSON_STRING;
        return 1;
    }
    if (c == 'n') {
        if ((size_t)(parser->end - parser->cur) >= 4 &&
            TINYGLTF_JSON_MEMCMP(parser->cur, "null", 4) == 0) {
            out_value->type = TG3JSON_NULL;
            parser->cur = &parser->cur[4];
            return 1;
        }
        tg3json__set_error(parser, parser->cur);
        return 0;
    }
    if (c == 't') {
        if ((size_t)(parser->end - parser->cur) >= 4 &&
            TINYGLTF_JSON_MEMCMP(parser->cur, "true", 4) == 0) {
            out_value->type = TG3JSON_BOOL;
            out_value->u.boolean = 1;
            parser->cur = &parser->cur[4];
            return 1;
        }
        tg3json__set_error(parser, parser->cur);
        return 0;
    }
    if (c == 'f') {
        if ((size_t)(parser->end - parser->cur) >= 5 &&
            TINYGLTF_JSON_MEMCMP(parser->cur, "false", 5) == 0) {
            out_value->type = TG3JSON_BOOL;
            out_value->u.boolean = 0;
            parser->cur = &parser->cur[5];
            return 1;
        }
        tg3json__set_error(parser, parser->cur);
        return 0;
    }
    ok = tg3json__parse_number(parser, out_value, f64);
    return ok;
}

static int tg3json__parse_impl(const char *data, size_t len, size_t depth_limit,
                               size_t memory_budget, size_t max_single_alloc,
                               size_t max_string_length, int parse_float32,
                               tg3json_value *out_value,
                               const char **out_error_pos) {
    tg3json__parser *parser;
    tg3json__f64_scratch *f64_scratch;
    const char *p;
    int ok;

    if (out_error_pos) *out_error_pos = NULL;
    if (!out_value) return 0;
    tg3json__init_value(out_value);
    if (!data) return 0;

    parser = (tg3json__parser *)tg3json__mem_alloc(sizeof(*parser));
    if (!parser) return 0;
    f64_scratch = (tg3json__f64_scratch *)tg3json__mem_alloc(sizeof(*f64_scratch));
    if (!f64_scratch) {
        tg3json__mem_free_any(parser);
        return 0;
    }

    parser->cur = data;
    parser->end = &data[len];
    parser->error = NULL;
    parser->depth_limit = depth_limit ? depth_limit : 256;
    parser->memory_budget = memory_budget;
    parser->max_single_alloc = max_single_alloc;
    parser->max_string_length = max_string_length;
    parser->allocated = 0;
    parser->parse_float32 = parse_float32;
    parser->sbuf = NULL;
    parser->slen = 0;
    parser->scap = 0;
    parser->ucp = 0;

    p = tg3json__skip_ws(parser->cur, parser->end);
    parser->cur = p;
    if (parser->cur >= parser->end) {
        if (out_error_pos) *out_error_pos = data;
        tg3json__mem_free_any(parser);
        tg3json__mem_free_any(f64_scratch);
        return 0;
    }

    ok = tg3json__parse_value(parser, 0, out_value, f64_scratch);
    if (!ok) {
        if (out_error_pos) *out_error_pos = parser->error ? parser->error : parser->cur;
        tg3json_value_free(out_value);
        tg3json__mem_free_any(parser);
        tg3json__mem_free_any(f64_scratch);
        return 0;
    }

    p = tg3json__skip_ws(parser->cur, parser->end);
    parser->cur = p;
    if (parser->cur != parser->end) {
        if (out_error_pos) *out_error_pos = parser->cur;
        tg3json_value_free(out_value);
        tg3json__mem_free_any(parser);
        tg3json__mem_free_any(f64_scratch);
        return 0;
    }

    tg3json__mem_free_any(parser);
    tg3json__mem_free_any(f64_scratch);
    return 1;
}

int tg3json_parse_n_opts(const char *data, size_t len,
                         const tg3json_parse_options *options,
                         tg3json_value *out_value,
                         const char **out_error_pos) {
    size_t dl;
    size_t bud;
    size_t maxs;
    size_t maxstr;
    int pf;
    int ok;
    if (options) {
        dl = options->depth_limit;
        bud = options->memory_budget;
        maxs = options->max_single_alloc;
        maxstr = options->max_string_length;
        pf = options->parse_float32;
    } else {
        dl = 0;
        bud = 0;
        maxs = 0;
        maxstr = 0;
        pf = 0;
    }
    ok = tg3json__parse_impl(data, len, dl, bud, maxs, maxstr, pf,
                             out_value, out_error_pos);
    return ok;
}

int tg3json_parse_n(const char *data, size_t len, size_t depth_limit,
                    tg3json_value *out_value, const char **out_error_pos) {
    int ok;
    ok = tg3json__parse_impl(data, len, depth_limit, 0, 0, 0, 0,
                             out_value, out_error_pos);
    return ok;
}

int tg3json_parse(const char *begin, const char *end, size_t depth_limit,
                  tg3json_value *out_value, const char **out_error_pos) {
    size_t len;
    int ok;
    if (!begin || !end || end < begin) {
        if (out_error_pos) *out_error_pos = begin;
        return 0;
    }
    len = (size_t)(end - begin);
    ok = tg3json__parse_impl(begin, len, depth_limit, 0, 0, 0, 0,
                             out_value, out_error_pos);
    return ok;
}

void tg3json_value_free(tg3json_value *value) {
    size_t i;
    if (!value) return;
    if (value->type == TG3JSON_STRING) {
        tg3json__mem_free_any(value->u.string.ptr);
    } else if (value->type == TG3JSON_ARRAY) {
        i = 0;
        while (i < value->u.array.count) {
            tg3json_value_free(&value->u.array.items[i]);
            ++i;
        }
        tg3json__mem_free_any(value->u.array.items);
    } else if (value->type == TG3JSON_OBJECT) {
        i = 0;
        while (i < value->u.object.count) {
            tg3json__mem_free_any(value->u.object.items[i].key);
            if (value->u.object.items[i].value) {
                tg3json_value_free(value->u.object.items[i].value);
                tg3json__mem_free_any(value->u.object.items[i].value);
            }
            ++i;
        }
        tg3json__mem_free_any(value->u.object.items);
    }
    tg3json__init_value(value);
}

void tg3json_value_init_null(tg3json_value *value) {
    tg3json__init_value(value);
}

void tg3json_value_init_bool(tg3json_value *value, int boolean_value) {
    tg3json__init_value(value);
    value->type = TG3JSON_BOOL;
    value->u.boolean = boolean_value ? 1 : 0;
}

void tg3json_value_init_int(tg3json_value *value, int64_t integer_value) {
    tg3json__init_value(value);
    value->type = TG3JSON_INT;
    value->u.integer = integer_value;
}

void tg3json_value_init_real(tg3json_value *value, double real_value) {
    tg3json__init_value(value);
    value->type = TG3JSON_REAL;
    value->u.real = real_value;
}

int tg3json_value_init_string_n(tg3json_value *value, const char *str, size_t len) {
    char *dst;
    tg3json__init_value(value);
    value->type = TG3JSON_STRING;
    dst = tg3json__strndup_local(str ? str : "", str ? len : 0);
    value->u.string.ptr = dst;
    if (!dst) {
        tg3json__init_value(value);
        return 0;
    }
    value->u.string.len = str ? len : 0;
    return 1;
}

int tg3json_value_init_string(tg3json_value *value, const char *str) {
    int ok;
    ok = tg3json_value_init_string_n(value, str, str ? TINYGLTF_JSON_STRLEN(str) : 0);
    return ok;
}

void tg3json_value_init_array(tg3json_value *value) {
    tg3json__init_value(value);
    value->type = TG3JSON_ARRAY;
}

void tg3json_value_init_object(tg3json_value *value) {
    tg3json__init_value(value);
    value->type = TG3JSON_OBJECT;
}

int tg3json_value_copy(tg3json_value *dst, const tg3json_value *src) {
    size_t i;
    tg3json__init_value(dst);
    if (!src) return 1;
    switch (src->type) {
        case TG3JSON_NULL:
            return 1;
        case TG3JSON_BOOL:
            tg3json_value_init_bool(dst, src->u.boolean);
            return 1;
        case TG3JSON_INT:
            tg3json_value_init_int(dst, src->u.integer);
            return 1;
        case TG3JSON_REAL:
            tg3json_value_init_real(dst, src->u.real);
            return 1;
        case TG3JSON_STRING:
            return tg3json_value_init_string_n(dst, src->u.string.ptr, src->u.string.len);
        case TG3JSON_ARRAY:
            tg3json_value_init_array(dst);
            for (i = 0; i < src->u.array.count; ++i) {
                if (!tg3json_array_append_copy(dst, &src->u.array.items[i])) {
                    tg3json_value_free(dst);
                    return 0;
                }
            }
            return 1;
        case TG3JSON_OBJECT:
            tg3json_value_init_object(dst);
            for (i = 0; i < src->u.object.count; ++i) {
                if (!tg3json_object_set_copy_n(dst, src->u.object.items[i].key,
                                               src->u.object.items[i].key_len,
                                               src->u.object.items[i].value)) {
                    tg3json_value_free(dst);
                    return 0;
                }
            }
            return 1;
    }
    return 0; /* unreachable: all enum cases handled above. */
}

const tg3json_value *tg3json_object_get_n(const tg3json_value *object,
                                          const char *key, size_t key_len) {
    size_t i;
    if (!object || object->type != TG3JSON_OBJECT) return NULL;
    for (i = 0; i < object->u.object.count; ++i) {
        const tg3json_object_entry *entry = &object->u.object.items[i];
        if (entry->key_len == key_len && TINYGLTF_JSON_MEMCMP(entry->key, key, key_len) == 0) {
            return entry->value;
        }
    }
    return NULL;
}

const tg3json_value *tg3json_object_get(const tg3json_value *object,
                                        const char *key) {
    if (!key) return NULL;
    return tg3json_object_get_n(object, key, TINYGLTF_JSON_STRLEN(key));
}

tg3json_value *tg3json_object_get_mut_n(tg3json_value *object,
                                        const char *key, size_t key_len) {
    size_t i;
    if (!object || object->type != TG3JSON_OBJECT) return NULL;
    for (i = 0; i < object->u.object.count; ++i) {
        tg3json_object_entry *entry = &object->u.object.items[i];
        if (entry->key_len == key_len && TINYGLTF_JSON_MEMCMP(entry->key, key, key_len) == 0) {
            return entry->value;
        }
    }
    return NULL;
}

tg3json_value *tg3json_object_get_mut(tg3json_value *object, const char *key) {
    if (!key) return NULL;
    return tg3json_object_get_mut_n(object, key, TINYGLTF_JSON_STRLEN(key));
}

const tg3json_object_entry *tg3json_object_at(const tg3json_value *object,
                                              size_t index) {
    if (!object || object->type != TG3JSON_OBJECT || index >= object->u.object.count) {
        return NULL;
    }
    return &object->u.object.items[index];
}

size_t tg3json_object_size(const tg3json_value *object) {
    if (!object || object->type != TG3JSON_OBJECT) return 0;
    return object->u.object.count;
}

int tg3json_object_set_take_n(tg3json_value *object, const char *key, size_t key_len,
                              tg3json_value *value) {
    tg3json_value *existing;
    tg3json_object_entry *entry;
    char *new_key;
    tg3json_value *new_value;
    int ok;
    if (!object || object->type != TG3JSON_OBJECT || !value || !key) return 0;
    existing = tg3json_object_get_mut_n(object, key, key_len);
    if (existing) {
        tg3json_value_free(existing);
        tg3json__copy_value_raw(existing, value);
        tg3json__init_value(value);
        return 1;
    }
    ok = tg3json__reserve_bytes((void **)&object->u.object.items,
                                sizeof(*object->u.object.items),
                                object->u.object.count + 1, object->u.object.count);
    if (!ok) {
        return 0;
    }
    entry = &object->u.object.items[object->u.object.count];
    new_key = tg3json__strndup_local(key, key_len);
    entry->key = new_key;
    if (!new_key) return 0;
    entry->key_len = key_len;
    new_value = (tg3json_value *)tg3json__mem_alloc(sizeof(tg3json_value));
    entry->value = new_value;
    if (!new_value) {
        tg3json__mem_free_any(new_key);
        entry->key = NULL;
        entry->key_len = 0;
        return 0;
    }
    tg3json__copy_value_raw(entry->value, value);
    tg3json__init_value(value);
    object->u.object.count += 1;
    return 1;
}

int tg3json_object_set_take(tg3json_value *object, const char *key,
                            tg3json_value *value) {
    int ok;
    if (!key) return 0;
    ok = tg3json_object_set_take_n(object, key, TINYGLTF_JSON_STRLEN(key), value);
    return ok;
}

int tg3json_object_set_copy_n(tg3json_value *object, const char *key, size_t key_len,
                              const tg3json_value *value) {
    tg3json_value copy;
    tg3json__init_value(&copy);
    if (!tg3json_value_copy(&copy, value)) return 0;
    if (!tg3json_object_set_take_n(object, key, key_len, &copy)) {
        tg3json_value_free(&copy);
        return 0;
    }
    return 1;
}

int tg3json_object_set_copy(tg3json_value *object, const char *key,
                            const tg3json_value *value) {
    if (!key) return 0;
    return tg3json_object_set_copy_n(object, key, TINYGLTF_JSON_STRLEN(key), value);
}

const tg3json_value *tg3json_array_get(const tg3json_value *array, size_t index) {
    if (!array || array->type != TG3JSON_ARRAY || index >= array->u.array.count) {
        return NULL;
    }
    return &array->u.array.items[index];
}

size_t tg3json_array_size(const tg3json_value *array) {
    if (!array || array->type != TG3JSON_ARRAY) return 0;
    return array->u.array.count;
}

int tg3json_array_append_take(tg3json_value *array, tg3json_value *value) {
    int ok;
    if (!array || array->type != TG3JSON_ARRAY || !value) return 0;
    ok = tg3json__reserve_bytes((void **)&array->u.array.items,
                                sizeof(*array->u.array.items),
                                array->u.array.count + 1, array->u.array.count);
    if (!ok) {
        return 0;
    }
    tg3json__copy_value_raw(&array->u.array.items[array->u.array.count], value);
    tg3json__init_value(value);
    array->u.array.count += 1;
    return 1;
}

int tg3json_array_append_copy(tg3json_value *array, const tg3json_value *value) {
    tg3json_value copy;
    tg3json__init_value(&copy);
    if (!tg3json_value_copy(&copy, value)) return 0;
    if (!tg3json_array_append_take(array, &copy)) {
        tg3json_value_free(&copy);
        return 0;
    }
    return 1;
}

static int tg3json__indent(tg3json__buffer *buf, int indent, int depth) {
    int i;
    int ok;
    if (indent <= 0) return 1;
    ok = tg3json__buf_putc(buf, '\n');
    if (!ok) return 0;
    for (i = 0; i < indent * depth; ++i) {
        ok = tg3json__buf_putc(buf, ' ');
        if (!ok) return 0;
    }
    return 1;
}

static char tg3json__hex_lower(unsigned int v) {
    if (v < 10u) return (char)('0' + v);
    return (char)('a' + (v - 10u));
}

/* Write the JSON escape sequence for byte c into esc (at most 6 bytes) and
 * return its byte length; return 0 when c needs no escaping. */
static size_t tg3json__json_escape_byte(char *esc, unsigned char c) {
    if (c == '"' || c == '\\') {
        esc[0] = '\\';
        esc[1] = (char)c;
        return 2;
    }
    if (c == '\b') { esc[0] = '\\'; esc[1] = 'b'; return 2; }
    if (c == '\f') { esc[0] = '\\'; esc[1] = 'f'; return 2; }
    if (c == '\n') { esc[0] = '\\'; esc[1] = 'n'; return 2; }
    if (c == '\r') { esc[0] = '\\'; esc[1] = 'r'; return 2; }
    if (c == '\t') { esc[0] = '\\'; esc[1] = 't'; return 2; }
    if (c < 0x20u) {
        esc[0] = '\\';
        esc[1] = 'u';
        esc[2] = '0';
        esc[3] = '0';
        esc[4] = tg3json__hex_lower((unsigned int)c >> 4);
        esc[5] = tg3json__hex_lower((unsigned int)c % 16u);
        return 6;
    }
    return 0;
}

static int tg3json__real_token_is_nonfinite(const char *numbuf) {
    char c = (numbuf[0] == '-') ? numbuf[1] : numbuf[0];
    return c == 'n' || c == 'N' || c == 'i' || c == 'I';
}

static int tg3json__stringify_quoted(tg3json__buffer *buf, const char *ptr, size_t len,
                                     char *esc) {
    size_t i;
    size_t en;
    unsigned char c;
    int ok;
    ok = tg3json__buf_putc(buf, '"');
    if (!ok) return 0;
    for (i = 0; i < len; ++i) {
        c = (unsigned char)ptr[i];
        en = tg3json__json_escape_byte(esc, c);
        if (en != 0) {
            ok = tg3json__buf_append(buf, esc, en);
        } else {
            ok = tg3json__buf_putc(buf, (char)c);
        }
        if (!ok) return 0;
    }
    ok = tg3json__buf_putc(buf, '"');
    return ok;
}

/* Write the comma (when i > 0) and pretty-print newline/indentation (when
 * indent > 0) preceding an array element or object member key. Returns 1 on
 * success and 0 on the first buffer growth failure. */
static int tg3json__write_sep_indent(tg3json__buffer *buf, size_t i,
                                     int indent, int depth) {
    int ok;
    if (i > 0) {
        ok = tg3json__buf_putc(buf, ',');
        if (!ok) return 0;
    }
    if (indent > 0) {
        ok = tg3json__indent(buf, indent, depth + 1);
        if (!ok) return 0;
    }
    return 1;
}

/* Close an array or object: optional closing newline/indentation when
 * pretty-printing a non-empty container, then the closing bracket byte.
 * Returns 1 on success and 0 on buffer growth failure. */
static int tg3json__close_container(tg3json__buffer *buf, char close_ch,
                                    int indent, size_t count, int depth) {
    int ok;
    if (indent > 0 && count > 0) {
        ok = tg3json__indent(buf, indent, depth);
        if (!ok) return 0;
    }
    ok = tg3json__buf_putc(buf, close_ch);
    return ok;
}

/* Write a dtoa-produced real token (NUL-terminated in `numbuf`), mapping
 * nonfinite tokens to the JSON literal `null`. Returns 1 on success and 0
 * on buffer growth failure. */
static int tg3json__write_real_token(tg3json__buffer *buf, char *numbuf) {
    int nonfinite;
    int ok;
    nonfinite = tg3json__real_token_is_nonfinite(numbuf);
    if (nonfinite) {
        ok = tg3json__buf_append(buf, "null", 4);
        return ok;
    }
    ok = tg3json__buf_append(buf, numbuf, TINYGLTF_JSON_STRLEN(numbuf));
    return ok;
}

/* Format a signed integer value into `numbuf` with `tg3json__itoa` and
 * append the produced decimal bytes to the writer buffer. Returns 1 on
 * success and 0 on buffer growth failure. */
static int tg3json__write_int_token(tg3json__buffer *buf, int64_t value, char *numbuf) {
    size_t n;
    int ok;
    n = tg3json__itoa(value, numbuf);
    ok = tg3json__buf_append(buf, numbuf, n);
    return ok;
}

/* Write the JSON literal for TG3JSON_NULL or TG3JSON_BOOL (`bval` selects
 * `true`/`false`). Returns 1 on success and 0 on buffer growth failure. */
static int tg3json__write_lit_token(tg3json__buffer *buf, int type, int bval) {
    int ok;
    if (type == TG3JSON_BOOL) {
        if (bval) {
            ok = tg3json__buf_append(buf, "true", 4);
        } else {
            ok = tg3json__buf_append(buf, "false", 5);
        }
    } else {
        ok = tg3json__buf_append(buf, "null", 4);
    }
    return ok;
}

/* Write the object key/value separator: `:` plus a single space when
 * pretty-printing (`indent > 0`). Returns 1 on success and 0 on buffer
 * growth failure. */
static int tg3json__write_colon_sep(tg3json__buffer *buf, int indent) {
    int ok;
    ok = tg3json__buf_putc(buf, ':');
    if (!ok) return 0;
    if (indent > 0) {
        ok = tg3json__buf_putc(buf, ' ');
        if (!ok) return 0;
    }
    return 1;
}

/* Write a JSON string token (quoted and escaped) from raw bytes `s` of
 * length `len` using `escbuf` as scratch space for escape sequences.
 * Returns 1 on success and 0 on buffer growth failure. */
static int tg3json__write_string_token(tg3json__buffer *buf, const char *s,
                                       size_t len, char *escbuf) {
    int ok;
    ok = tg3json__stringify_quoted(buf, s, len, escbuf);
    return ok;
}

/* Write the opening bracket byte (`[` or `{`) of a container. Returns 1
 * on success and 0 on buffer growth failure. */
static int tg3json__write_open_bracket(tg3json__buffer *buf, char open_ch) {
    int ok;
    ok = tg3json__buf_putc(buf, open_ch);
    return ok;
}

/* NUL-terminate the formatted real token at `numbuf[n]` and write it to
 * `buf` (mapping non-finite tokens to `null`). Returns 1 on success and 0
 * on failure. */
static int tg3json__write_real_token_at(tg3json__buffer *buf, char *numbuf,
                                        size_t n) {
    int ok;
    numbuf[n] = '\0';
    ok = tg3json__write_real_token(buf, numbuf);
    return ok;
}

/* Write an object member key (quoted/escaped) followed by the colon
 * separator. Returns 1 on success and 0 on buffer growth failure. */
static int tg3json__write_key_colon(tg3json__buffer *buf, const char *key,
                                    size_t key_len, char *escbuf, int indent) {
    int ok, ok2;
    ok = tg3json__write_string_token(buf, key, key_len, escbuf);
    if (!ok) return 0;
    ok2 = tg3json__write_colon_sep(buf, indent);
    return ok2;
}

static int tg3json__stringify_value_ex(tg3json__buffer *buf, const tg3json_value *value,
                                       int indent, int depth, char *numbuf) {
    size_t i;
    int ok;
    char *dend;
    switch (value->type) {
        case TG3JSON_NULL:
            ok = tg3json__write_lit_token(buf, TG3JSON_NULL, 0);
            return ok;
        case TG3JSON_BOOL:
            ok = tg3json__write_lit_token(buf, TG3JSON_BOOL, value->u.boolean);
            return ok;
        case TG3JSON_INT:
            ok = tg3json__write_int_token(buf, value->u.integer, numbuf);
            return ok;
        case TG3JSON_REAL:
            dend = tg3json__dtoa_c(value->u.real, numbuf);
            ok = tg3json__write_real_token_at(buf, numbuf,
                (size_t)(dend - numbuf));
            return ok;
        case TG3JSON_STRING:
            ok = tg3json__write_string_token(buf, value->u.string.ptr,
                                             value->u.string.len, numbuf);
            return ok;
        case TG3JSON_ARRAY:
            ok = tg3json__write_open_bracket(buf, '[');
            if (!ok) return 0;
            for (i = 0; i < value->u.array.count; ++i) {
                ok = tg3json__write_sep_indent(buf, i, indent, depth);
                if (!ok) return 0;
                ok = tg3json__stringify_value_ex(buf, &value->u.array.items[i],
                                                 indent, depth + 1, numbuf);
                if (!ok) return 0;
            }
            ok = tg3json__close_container(buf, ']', indent, value->u.array.count, depth);
            return ok;
        case TG3JSON_OBJECT:
            ok = tg3json__write_open_bracket(buf, '{');
            if (!ok) return 0;
            for (i = 0; i < value->u.object.count; ++i) {
                ok = tg3json__write_sep_indent(buf, i, indent, depth);
                if (!ok) return 0;
                ok = tg3json__write_key_colon(buf, value->u.object.items[i].key,
                                              value->u.object.items[i].key_len,
                                              numbuf, indent);
                if (!ok) return 0;
                ok = tg3json__stringify_value_ex(buf, value->u.object.items[i].value,
                                                 indent, depth + 1, numbuf);
                if (!ok) return 0;
            }
            ok = tg3json__close_container(buf, '}', indent, value->u.object.count, depth);
            return ok;
    }
    return 0; /* unreachable: all enum cases handled above. */
}

/* Shared tail of tg3json_stringify / tg3json_stringify_pretty once the root
 * value has been written (or failed) into *buf. `numbuf` ownership stays with
 * the caller's stack frame. Byte-identical to inlining this tail. */
static char *tg3json__stringify_result(int ok, size_t *out_len,
                                       tg3json__buffer *buf) {
    char *ndata;
    if (!ok) {
        tg3json__mem_free_any(buf->data);
        if (out_len) *out_len = 0;
        return NULL;
    }
    if (!buf->data) {
        ndata = (char *)tg3json__mem_alloc(1);
        if (!ndata) {
            if (out_len) *out_len = 0;
            return NULL;
        }
        ndata[0] = '\0';
        buf->data = ndata;
    }
    if (out_len) *out_len = buf->len;
    return buf->data;
}

char *tg3json_stringify(const tg3json_value *value, size_t *out_len) {
    tg3json__buffer buf;
    char numbuf[64];
    int ok;
    char *ret;
    buf.parser = NULL;
    buf.data = NULL;
    buf.len = 0;
    buf.cap = 0;
    if (!value) {
        if (out_len) *out_len = 0;
        return NULL;
    }
    ok = tg3json__stringify_value_ex(&buf, value, 0, 0, numbuf);
    ret = tg3json__stringify_result(ok, out_len, &buf);
    return ret;
}

char *tg3json_stringify_pretty(const tg3json_value *value, int indent, size_t *out_len) {
    tg3json__buffer buf;
    char numbuf[64];
    int ok;
    char *ret;
    buf.parser = NULL;
    buf.data = NULL;
    buf.len = 0;
    buf.cap = 0;
    if (!value) {
        if (out_len) *out_len = 0;
        return NULL;
    }
    ok = tg3json__stringify_value_ex(&buf, value, indent > 0 ? indent : 0, 0, numbuf);
    ret = tg3json__stringify_result(ok, out_len, &buf);
    return ret;
}

#endif /* TINYGLTF_JSON_C_IMPLEMENTATION */
#endif /* TINYGLTF_JSON_C_H_ */
