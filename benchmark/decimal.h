#ifndef TINYGLTF_BENCHMARK_DECIMAL_H
#define TINYGLTF_BENCHMARK_DECIMAL_H

#include <charconv>
#include <cstdlib>
#include <limits>

/* Locale-independent numeric fields for JSON, CSV and console reports.
 * Room for the sign, all fixed-point integer digits, dot and up to eight
 * fractional digits, plus a terminator. */
struct BenchDecimal {
    char text[std::numeric_limits<double>::max_exponent10 + 16];
    std::size_t size;

    BenchDecimal(double value, int precision,
                 std::chars_format format = std::chars_format::fixed) {
        auto result = std::to_chars(text, text + sizeof(text) - 1, value, format, precision);
        if (result.ec != std::errc{}) std::abort();
        *result.ptr = '\0';
        size = static_cast<std::size_t>(result.ptr - text);
    }
};

#endif
