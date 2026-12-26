/* Standalone finite binary64 writer regression campaign.
 * cc -std=c11 -O2 formal/tools/dtoa_check.c -o /tmp/dtoa_check
 */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#ifdef TINYGLTF_JSON_NO_STDLIB
#include <stdlib.h>
#define TINYGLTF_JSON_MALLOC malloc
#define TINYGLTF_JSON_FREE free
#endif
#define TINYGLTF_JSON_C_IMPLEMENTATION
#include "../../tinygltf_json_c.h"

static int check(uint64_t bits) {
    double x, y;
    char buf[64];
    char *end;
    tg3json_value value;
    memcpy(&x, &bits, sizeof x);
    end = tg3json__dtoa_c(x, buf);
    if (end <= buf || end >= buf + sizeof buf) return 0;
    *end = 0;
    if (!tg3json_parse(buf, end, 128, &value, NULL)) goto fail;
    if (value.type == TG3JSON_INT) y = (double)value.u.integer;
    else if (value.type == TG3JSON_REAL) y = value.u.real;
    else {
        tg3json_value_free(&value);
        goto fail;
    }
    if (tg3json__double_bits(y) == bits) return 1;
fail:
    fprintf(stderr, "binary64 %016" PRIx64 " failed with %s\n", bits, buf);
    return 0;
}

int main(void) {
    static const uint64_t mantissas[] = {
        0, 1, 2, 0x7ffffffffffff, 0x8000000000000, 0xffffffffffffe, 0xfffffffffffff
    };
    uint64_t state = 1;
    unsigned count = 0;
    for (uint64_t e = 0; e < 2047; ++e)
        for (unsigned i = 0; i < sizeof mantissas / sizeof *mantissas; ++i)
            for (uint64_t sign = 0; sign < 2; ++sign) {
                if (!check((sign << 63) | (e << 52) | mantissas[i])) return 1;
                ++count;
            }
    for (unsigned i = 0; i < 1000000;) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        if (((state >> 52) & 2047) == 2047) continue;
        if (!check(state)) return 1;
        ++i;
        ++count;
    }
    printf("%u finite binary64 round trips passed\n", count);
    return 0;
}
