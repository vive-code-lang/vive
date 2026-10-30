#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <span>
#include <utility>
#include <vector>

extern "C" bool sort_clock_begin(uint64_t);
extern "C" bool sort_clock_end(uint64_t);

static uint64_t input_value(uint64_t i, uint64_t n, uint64_t shape) {
    switch (shape) {
    case 0: return i;
    case 1: return n - i;
    case 2: return (i * 11939 + 17) % 97;
    case 3: {
        uint64_t x = (i ^ (i >> 30)) * UINT64_C(13787848793156543929);
        x = (x ^ (x >> 27)) * UINT64_C(10723151780598845931);
        return x ^ (x >> 31);
    }
    case 4: return std::min(i, n - i);
    default: return 17;
    }
}

static uint64_t rank_of(uint64_t value, bool reverse) {
    uint64_t rank = value >> 32;
    return reverse ? ~rank : rank;
}

// The original position breaks key ties. A cycle of k original residents
// takes k-1 swaps, and neither comparison nor permutation projects a key.
static size_t sort_cached(std::span<uint64_t> child, bool reverse) {
    if (child.size() < 2) return 0;
    std::vector<std::pair<uint64_t, size_t>> keys;
    keys.reserve(child.size());
    size_t calls = 0;
    for (size_t i = 0; i < child.size(); ++i) {
        keys.emplace_back(rank_of(child[i], reverse), i);
        ++calls;
    }
    std::sort(keys.begin(), keys.end());
    for (size_t first = 0; first < child.size(); ++first) {
        size_t at = first;
        while (keys[at].second != first) {
            size_t source = keys[at].second;
            std::swap(child[at], child[source]);
            keys[at].second = at;
            at = source;
        }
        keys[at].second = at;
    }
    return calls;
}

extern "C" bool vive_sort_case(uint64_t n, uint64_t cut, uint64_t reverse, uint64_t shape, uint64_t *digest) {
    std::vector<uint64_t> words;
    words.reserve(n);
    for (uint64_t i = 0; i < n; ++i) words.push_back((input_value(i,n,shape) << 32) | i);
    auto expected = words;
    sort_clock_begin(cut);
    size_t calls = sort_cached(std::span(words).subspan(cut), reverse != 0);
    sort_clock_end(cut);
    assert(calls == (n-cut < 2 ? 0 : n-cut));
    std::stable_sort(expected.begin()+cut, expected.end(), [reverse](uint64_t a, uint64_t b) {
        return rank_of(a, reverse != 0) < rank_of(b, reverse != 0);
    });
    assert(words == expected);
#ifdef CACHED_TRACE
    std::ofstream output(std::getenv("VIVE_CACHED_OUTPUT"), std::ios::binary);
    if (!words.empty()) output.write(reinterpret_cast<const char *>(words.data()), words.size()*sizeof(uint64_t));
    assert(output.good());
    std::ofstream count(std::getenv("VIVE_CACHED_COUNT"));
    count << calls << '\n';
    assert(count.good());
#endif
    uint64_t h = 7;
    for (uint64_t word : words) h = h*33 + word;
    *digest = h;
    return true;
}
