#include <algorithm>
#include <cstddef>
#include <cstdint>

extern "C" double cpp_distance(const float *table, size_t entries, const uint8_t *code,
                               size_t n, size_t m) {
    double total = 0;
    for (size_t j = 0; j < std::min(n, m); ++j) {
        const size_t at = j * 256 + code[j];
        if (at < entries) total += table[at];
    }
    return total;
}

extern "C" double cpp_rows(const float *table, size_t entries, const uint8_t *code,
                           size_t n, size_t m) {
    const size_t used = std::min(n, m);
    if (used > entries / 256) return cpp_distance(table, entries, code, n, m);
    double total = 0;
    for (size_t j = 0; j < used; ++j) total += table[j * 256 + code[j]];
    return total;
}
