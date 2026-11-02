// Matched C++ comparator on the same selected initialized child as stock Rust.
#include <algorithm>
#include <cstdint>
#include <functional>
#include <vector>

extern "C" bool sort_clock_begin(std::uint64_t);
extern "C" bool sort_clock_end(std::uint64_t);
#ifdef CAPTURE_WORDS
extern "C" bool sort_capture_word(std::uint64_t);
#endif

static std::uint64_t input(std::uint64_t index, std::uint64_t count, std::uint64_t shape) {
    switch (shape) {
    case 0: return index;
    case 1: return count - index;
    case 2: return (index * 11939 + 17) % 97;
    case 3: {
        auto value = index;
        value = (value ^ (value >> 30)) * UINT64_C(13787848793156543929);
        value = (value ^ (value >> 27)) * UINT64_C(10723151780598845931);
        return value ^ (value >> 31);
    }
    default:
        if (!(index & 31) && index + 1 < count) return index + 1;
        if ((index & 31) == 1) return index - 1;
        return index;
    }
}

extern "C" bool vive_sort_case(std::uint64_t n, std::uint64_t cut, std::uint64_t half,
                               std::uint64_t shape, std::uint64_t *result) {
    std::vector<std::uint64_t> values;
    values.reserve(n);
    for (std::uint64_t i = 0; i < n; ++i) values.push_back(input(i, n, shape));
    if (cut > n) return false;
    auto middle = values.begin() + cut;
    auto first = half ? middle : values.begin();
    auto last = half ? values.end() : middle;
    sort_clock_begin(cut);
#ifdef SORT_DESCENDING
    std::sort(first, last, std::greater<std::uint64_t>{});
#else
    std::sort(first, last);
#endif
    sort_clock_end(cut);
    std::uint64_t digest = 7;
    for (auto it = values.rbegin(); it != values.rend(); ++it) {
#ifdef CAPTURE_WORDS
        sort_capture_word(*it);
#endif
        digest = digest * 33 + *it;
    }
    *result = digest;
    return true;
}
