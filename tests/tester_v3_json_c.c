#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Keep libc numeric conversion out of the JSON implementation, even on
 * machines where the only installed decimal separator is a dot. */
#define snprintf(...) TG3JSON_FORBIDDEN_SNPRINTF
#define strtod(...) TG3JSON_FORBIDDEN_STRTOD
#define TINYGLTF_JSON_C_IMPLEMENTATION
#include "tinygltf_json_c.h"
#undef strtod
#undef snprintf

static uint64_t dbl_bits(double v) {
  uint64_t bits;
  memcpy(&bits, &v, sizeof(bits));
  return bits;
}

static double dbl_from_bits(uint64_t bits) {
  double v;
  memcpy(&v, &bits, sizeof(v));
  return v;
}

static int check_stringify(const char *json, const char *expected) {
  tg3json_value v;
  const char *err = NULL;
  char *out;
  size_t out_len = 0;
  int ok = 1;
  if (!tg3json_parse(json, json + strlen(json), 128, &v, &err)) {
    fprintf(stderr, "parse failed for %s at %td\n", json, err ? err - json : -1);
    return 0;
  }
  out = tg3json_stringify(&v, &out_len);
  if (!out || strcmp(out, expected) != 0) {
    fprintf(stderr, "stringify(%s) = %s, expected %s\n",
            json, out ? out : "(null)", expected);
    ok = 0;
  }
  if (out) TINYGLTF_JSON_FREE(out);
  tg3json_value_free(&v);
  return ok;
}

static int check_parse_rejects(const char *json) {
  tg3json_value v;
  const char *err = NULL;
  if (tg3json_parse(json, json + strlen(json), 128, &v, &err)) {
    fprintf(stderr, "parse unexpectedly accepted %s\n", json);
    tg3json_value_free(&v);
    return 0;
  }
  return 1;
}

static int check_roundtrip(const char *json) {
  tg3json_value a;
  tg3json_value b;
  const char *err = NULL;
  char *out;
  size_t out_len = 0;
  int ok = 1;
  if (!tg3json_parse(json, json + strlen(json), 128, &a, &err)) return 0;
  out = tg3json_stringify(&a, &out_len);
  if (!out || !tg3json_parse(out, out + out_len, 128, &b, &err)) {
    ok = 0;
  } else if (a.type != TG3JSON_REAL ||
             !((b.type == TG3JSON_REAL && dbl_bits(a.u.real) == dbl_bits(b.u.real)) ||
               (b.type == TG3JSON_INT && dbl_bits(a.u.real) == dbl_bits((double)b.u.integer)))) {
    fprintf(stderr, "roundtrip changed bits: %s -> %s\n", json, out);
    ok = 0;
  }
  if (out) TINYGLTF_JSON_FREE(out);
  tg3json_value_free(&a);
  tg3json_value_free(&b);
  return ok;
}

static int check_parse_bits(const char *json, uint64_t expected_bits) {
  tg3json_value v;
  const char *err = NULL;
  if (!tg3json_parse(json, json + strlen(json), 128, &v, &err)) {
    fprintf(stderr, "parse failed for %s at %td\n", json, err ? err - json : -1);
    return 0;
  }
  if (v.type != TG3JSON_REAL || dbl_bits(v.u.real) != expected_bits) {
    fprintf(stderr, "parse bits mismatch: %s -> 0x%llx, expected 0x%llx\n",
            json, (unsigned long long)(v.type == TG3JSON_REAL ? dbl_bits(v.u.real) : 0),
            (unsigned long long)expected_bits);
    tg3json_value_free(&v);
    return 0;
  }
  tg3json_value_free(&v);
  return 1;
}

static int check_parse_float32(void) {
  static const char json[] = "0.10000000149011612";
  tg3json_parse_options opts;
  tg3json_value v;
  const char *err = NULL;
  double expected = (double)(float)0.10000000149011612;
  memset(&opts, 0, sizeof(opts));
  opts.parse_float32 = 1;
  if (!tg3json_parse_n_opts(json, strlen(json), &opts, &v, &err)) {
    fprintf(stderr, "parse_float32 parse failed\n");
    return 0;
  }
  if (v.type != TG3JSON_REAL || dbl_bits(v.u.real) != dbl_bits(expected)) {
    fprintf(stderr, "parse_float32 did not round through float\n");
    tg3json_value_free(&v);
    return 0;
  }
  tg3json_value_free(&v);
  return 1;
}

/* Correctly rounded decimal -> binary64 vectors.  Expected bits come from
 * strtod / Python float(); every one of these differed or was at risk under the
 * former long-double conversion. */
static int check_parse_exact_vectors(void) {
  static const struct { const char *text; uint64_t bits; } cases[] = {
    { "0.1", 0x3fb999999999999aULL },
    { "0.2", 0x3fc999999999999aULL },
    { "0.3", 0x3fd3333333333333ULL },
    { "1.23456789012345678901", 0x3ff3c0ca428c59fbULL },
    { "2.2250738585072011e-308", 0x000fffffffffffffULL },
    { "2.2250738585072012e-308", 0x0010000000000000ULL },
    { "2.2250738585072013e-308", 0x0010000000000000ULL },
    { "2.2250738585072014e-308", 0x0010000000000000ULL },
    { "5e-324", 0x0000000000000001ULL },
    { "2.4703282292062328e-324", 0x0000000000000001ULL },
    { "1e-323", 0x0000000000000002ULL },
    { "1e-400", 0x0000000000000000ULL },
    { "1.7976931348623157e308", 0x7fefffffffffffffULL },
    { "9007199254740993.0", 0x4340000000000000ULL },
    { "9007199254740992.5", 0x4340000000000000ULL },
    { "0.30000001192092896", 0x3fd3333340000000ULL },
    { "122593766.413195945322513580322265626", 0x419d3a8799a71cd7ULL },
    { "123456789012345678901234567890e-30", 0x3fbf9add3746f65fULL },
    { "0.0000000000000000000000000000000000000001", 0x37a16c262777579cULL },
    { "3.4028234663852886e38", 0x47efffffe0000000ULL },
    /* exact midpoint between 1 and 1 + 2^-52: ties to even -> 1 */
    { "1.00000000000000011102230246251565404236316680908203125", 0x3ff0000000000000ULL },
    /* one digit above / below that midpoint */
    { "1.0000000000000001110223024625156540423631668090820312500000000001",
      0x3ff0000000000001ULL },
    { "1.0000000000000001110223024625156540423631668090820312499999999999",
      0x3ff0000000000000ULL },
    /* rounding carry into the exponent */
    { "0.9999999999999999999999999999999999999999999999999999999999999999",
      0x3ff0000000000000ULL },
    { "0.0", 0x0000000000000000ULL },
    { "-0.0", 0x8000000000000000ULL },
    { "0e-99999999999999999999", 0x0000000000000000ULL },
    { "-0e99999999999999999999", 0x8000000000000000ULL },
    /* just below the overflow threshold rounds to max finite */
    { "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791",
      0x7fefffffffffffffULL },
  };
  size_t i;
  for (i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
    if (!check_parse_bits(cases[i].text, cases[i].bits)) return 0;
  }
  /* Overflowing literals are rejected rather than parsed as infinity. */
  if (!check_parse_rejects("1e400")) return 0;
  if (!check_parse_rejects("1e")) return 0;
  if (!check_parse_rejects("1e+")) return 0;
  if (!check_parse_rejects("1E-")) return 0;
  if (!check_parse_rejects("1.")) return 0;
  if (!check_parse_rejects(".1")) return 0;
  if (!check_parse_rejects("01")) return 0;
  if (!check_parse_rejects("+1")) return 0;
  if (!check_parse_rejects("--1")) return 0;
  /* exact overflow threshold (midpoint between max finite and 2^1024) */
  if (!check_parse_rejects("179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792")) return 0;
  /* 800-digit prefix of the 1 + 2^-53 midpoint plus a nonzero 801st digit:
   * the sticky tail rounds upward even though the kept digits tie. */
  {
    static char lit[804];
    static const char prefix[] =
        "1.00000000000000011102230246251565404236316680908203125";
    size_t n = sizeof(prefix) - 1, i;
    memcpy(lit, prefix, n);
    for (i = n; i < 801; ++i) lit[i] = '0';
    lit[801] = '1';
    lit[802] = '\0';
    if (!check_parse_bits(lit, 0x3ff0000000000001ULL)) return 0;
  }
  if (!check_parse_rejects("1" "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000")) return 0;
  return 1;
}

static int check_dtoa_bits(uint64_t bits) {
  tg3json_value v;
  char *out;
  size_t len = 0;
  int ok;
  tg3json_value_init_real(&v, dbl_from_bits(bits));
  out = tg3json_stringify(&v, &len);
  ok = out != NULL &&
       tg3json_parse(out, out + len, 128, &v, NULL) &&
       ((v.type == TG3JSON_REAL && dbl_bits(v.u.real) == bits) ||
        (v.type == TG3JSON_INT && dbl_bits((double)v.u.integer) == bits));
  if (!ok) {
    fprintf(stderr, "dtoa roundtrip changed bits: 0x%llx -> %s\n",
            (unsigned long long)bits, out ? out : "(null)");
  }
  if (out) TINYGLTF_JSON_FREE(out);
  tg3json_value_free(&v);
  return ok;
}

/* Parse/write must agree bit for bit on hard doubles (subnormals, ties,
 * extremes), including the asymmetric boundaries around powers of two. */
static int check_dtoa_roundtrip_vectors(void) {
  static const uint64_t bits[] = {
    0x0000000000000001ULL, 0x0000000000000002ULL, 0x000fffffffffffffULL,
    0x0010000000000000ULL, 0x3fb999999999999aULL, 0x3fd3333340000000ULL,
    0x3ff0000000000001ULL, 0x419d3a8799a71cd7ULL, 0x7fefffffffffffffULL,
    0x4340000000000000ULL, 0x8000000000000000ULL, 0xbfefffffffffffffULL
  };
  size_t i;
  uint64_t exponent;
  for (i = 0; i < sizeof(bits) / sizeof(bits[0]); ++i) {
    if (!check_dtoa_bits(bits[i])) return 0;
  }
  for (exponent = 1; exponent < 2047; ++exponent) {
    uint64_t power = exponent << 52;
    if (!check_dtoa_bits(power - 1) || !check_dtoa_bits(power) ||
        !check_dtoa_bits(power + 1)) return 0;
  }
  return 1;
}

static int check_nonfinite_stringifies_to_null(void) {
  tg3json_value v;
  char *out;
  size_t len = 0;
  int ok;
  tg3json_value_init_real(&v, dbl_from_bits(0x7ff0000000000000ULL));
  out = tg3json_stringify(&v, &len);
  ok = out && strcmp(out, "null") == 0;
  if (!ok) fprintf(stderr, "inf stringify = %s\n", out ? out : "(null)");
  if (out) TINYGLTF_JSON_FREE(out);
  tg3json_value_free(&v);
  if (!ok) return 0;

  tg3json_value_init_real(&v, dbl_from_bits(0x7ff8000000000001ULL));
  out = tg3json_stringify(&v, &len);
  ok = out && strcmp(out, "null") == 0;
  if (!ok) fprintf(stderr, "nan stringify = %s\n", out ? out : "(null)");
  if (out) TINYGLTF_JSON_FREE(out);
  tg3json_value_free(&v);
  return ok;
}

int main(void) {
  int ok = 1;
  ok = check_stringify("1.0", "1") && ok;
  ok = check_stringify("-1.0", "-1") && ok;
  ok = check_stringify("0.1", "0.1") && ok;
  ok = check_stringify("0.0001", "0.0001") && ok;
  ok = check_stringify("0.00001", "1e-5") && ok;
  ok = check_stringify("1000000000000000.0", "1000000000000000") && ok;
  ok = check_stringify("10000000000000000.0", "1e16") && ok;
  ok = check_roundtrip("1.2345678901234567") && ok;
  ok = check_roundtrip("2.2250738585072014e-308") && ok;
  ok = check_roundtrip("5e-324") && ok;
  ok = check_roundtrip("-5e-324") && ok;
  ok = check_roundtrip("9007199254740993.0") && ok;
  ok = check_parse_bits("1.23456789012345678901", 0x3ff3c0ca428c59fbULL) && ok;
  ok = check_parse_bits("1.234567890123456789012345678901234567890e-100",
                        0x2b31482fe620c5d2ULL) && ok;
  ok = check_parse_bits("1.7976931348623157e308", 0x7fefffffffffffffULL) && ok;
  ok = check_parse_float32() && ok;
  ok = check_parse_exact_vectors() && ok;
  ok = check_dtoa_roundtrip_vectors() && ok;
  ok = check_parse_bits("1.5", 0x3ff8000000000000ULL) && ok;
  ok = check_parse_rejects("1,5") && ok;
  ok = check_stringify("1.5", "1.5") && ok;
  ok = check_stringify("-1.25e-7", "-1.25e-7") && ok;
  ok = check_stringify("9.999999999999999e22", "1e23") && ok;
  /* Exact binary quarters halfway between two 17-digit decimals. */
  ok = check_stringify("1000000000000000.25", "1000000000000000.2") && ok;
  ok = check_stringify("1000000000000000.75", "1000000000000000.8") && ok;
  ok = check_stringify("5e-324", "5e-324") && ok;
  ok = check_stringify("1.7976931348623157e308", "1.7976931348623157e308") && ok;
  ok = check_nonfinite_stringifies_to_null() && ok;
  ok = check_parse_rejects("+1") && ok;
  ok = check_parse_rejects("01") && ok;
  ok = check_parse_rejects("1.") && ok;
  ok = check_parse_rejects("1e") && ok;
  ok = check_parse_rejects("1e400") && ok;
  ok = check_parse_rejects("-1e400") && ok;
  ok = check_parse_rejects("1.7976931348623159e308") && ok;
  ok = check_parse_rejects("[1,]") && ok;
  /* RFC 8259 strings: malformed \u escapes and unpaired surrogates */
  ok = check_parse_rejects("\"\\uZZZZ\"") && ok;
  ok = check_parse_rejects("\"\\u12\"") && ok;
  ok = check_parse_rejects("\"\\u004\"") && ok;
  ok = check_parse_rejects("\"\\uDC00\"") && ok;
  ok = check_parse_rejects("\"\\uD800\"") && ok;
  ok = check_parse_rejects("\"\\uD800x\"") && ok;
  ok = check_parse_rejects("\"\\uD800\\u0041\"") && ok;
  ok = check_parse_rejects("\"\\uDBFF\\uDBFF\"") && ok;
  ok = check_parse_rejects("\"\\q\"") && ok;
  ok = check_stringify("\"\\uD83D\\uDE00\"", "\"\xF0\x9F\x98\x80\"") && ok;
  ok = check_stringify("\"\\u00e9\\u0041\\n\"", "\"\xC3\xA9" "A\\n\"") && ok;
  return ok ? 0 : 1;
}
