#include <algorithm>
#include <cstdint>
#include <functional>
#include <vector>

extern "C" bool sort_clock_begin(std::uint64_t);
extern "C" bool sort_clock_end(std::uint64_t);

static std::uint64_t word_at(std::uint64_t i, std::uint64_t n, std::uint64_t shape) {
    switch (shape) {
    case 0: return i;
    case 1: return n - i;
    case 2: return (i * 11939 + 17) % 97;
    case 3: {
        auto x = (i ^ (i >> 30)) * 13787848793156543929ULL;
        auto y = (x ^ (x >> 27)) * 10723151780598845931ULL;
        return y ^ (y >> 31);
    }
    default:
        if (i % 32 == 0 && i + 1 < n) return i + 1;
        if (i % 32 == 1) return i - 1;
        return i;
    }
}

extern "C" bool vive_sort_case(std::uint64_t n, std::uint64_t cut, std::uint64_t half,
                               std::uint64_t shape, std::uint64_t *digest) {
    std::vector<std::uint64_t> values(n);
    for (std::uint64_t i = 0; i < n; ++i) values[i] = word_at(i, n, shape);
    if (cut > n) return false;
    auto split = values.begin() + cut;
    auto first = half == 0 ? values.begin() : split;
    auto last = half == 0 ? split : values.end();
    sort_clock_begin(cut);
#ifdef DESCENDING
    std::sort(first, last, std::greater<>{});
#else
    std::sort(first, last);
#endif
    sort_clock_end(cut);
    std::uint64_t result = 7;
    for (auto it = values.rbegin(); it != values.rend(); ++it) result = result * 33 + *it;
    *digest = result;
    return true;
}
