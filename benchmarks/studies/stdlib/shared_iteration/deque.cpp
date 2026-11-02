#include <cstdint>
#include <deque>

using Word = std::uint64_t;

extern "C" bool vive_deque(Word n, Word mixed, Word passes, Word, Word *out) {
    std::deque<Word> queue;
    for (Word i = 0; i < n; ++i) queue.push_back(i * 2654435761ULL + 109);
    if (mixed) {
        for (Word i = 0; i < n / 4; ++i) {
            Word item = queue.front();
            queue.pop_front();
            queue.push_back(item);
        }
    }
    Word digest = 7;
    for (Word pass = 0; pass < passes; ++pass) {
        auto front = queue.cbegin();
        auto back = queue.cend();
        for (Word i = 0; i < n; ++i) {
            Word item = mixed && i % 2 ? *--back : *front++;
            digest = digest * 33 + item + n - i - 1;
        }
    }
    *out = digest;
    return true;
}
