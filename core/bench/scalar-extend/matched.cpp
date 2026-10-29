#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <limits>

using Word = std::uint64_t;

struct Words {
    Word *data = nullptr;
    std::size_t len = 0, cap = 0;

    bool reserve(std::size_t target) {
        if (target <= cap) return true;
        if (target > std::numeric_limits<std::size_t>::max() / sizeof(Word)) return false;
        void *next = std::realloc(data, target * sizeof(Word));
        if (!next) return false;
        data = static_cast<Word *>(next);
        cap = target;
        return true;
    }

    ~Words() { std::free(data); }
};

extern "C" __attribute__((noinline)) bool within_work(Words& vec, Word first, Word stop) {
    if (first > stop || stop > vec.len) return false;
    const auto count = stop - first;
    if (!count) return true;
    if (count > std::numeric_limits<Word>::max() - vec.len) return false;
    const auto target = vec.len + count;
    if (target > vec.cap) {
        auto next = target;
        if (!vec.cap) next = std::max<Word>(4, target);
        else if (vec.cap <= std::numeric_limits<Word>::max() / 2)
            next = std::max<Word>(vec.cap * 2, target);
        if (!vec.reserve(next)) return false;
        std::fill_n(vec.data + vec.len, count, Word{0});
    }
    std::memcpy(vec.data + vec.len, vec.data + first, count * sizeof(Word));
    vec.len = target;
    return true;
}

#ifdef WITHIN_CLOCK
extern "C" void within_start(), within_stop();
#endif

extern "C" bool vive_within(Word *out, std::size_t bytes, std::size_t n, std::size_t cap,
                            std::size_t first, std::size_t stop, Word *result) {
    Words vec;
    if (!vec.reserve(cap)) return false;
    for (std::size_t i = 0; i < n; ++i) vec.data[i] = i;
    vec.len = n;
#ifdef WITHIN_CLOCK
    within_start();
#endif
    const bool ok = within_work(vec, first, stop);
#ifdef WITHIN_CLOCK
    within_stop();
#endif
    if (!ok || vec.len > bytes / sizeof(Word)) return false;
    *result = vec.len;
    while (vec.len) {
        --vec.len;
        out[vec.len] = vec.data[vec.len];
    }
    return true;
}
