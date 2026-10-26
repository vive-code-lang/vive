#include <algorithm>
#include <cstdint>
#include <deque>
#include <memory>

namespace {
using Word = std::uint64_t;
struct Pair {
    std::unique_ptr<Word[]> data;
    std::size_t len;
};
template<class Make, class Fold>
bool rotate(Word n, Word mode, Word *out, Make make, Fold fold) {
    std::deque<decltype(make(0))> q;
    for (Word i = 0; i < n; ++i) {
        if (i < n / 2) q.push_front(make(i)); else q.push_back(make(i));
    }
    const Word count = n / 4;
    auto middle = mode & 1 ? q.end() - count : q.begin() + count;
    std::rotate(q.begin(), middle, q.end());
    Word h = 0;
    while (!q.empty()) {
        h = fold(h, q.front());
        q.pop_front();
    }
    *out = h;
    return true;
}
}
extern "C" bool run_rotate_words(Word n, Word mode, Word *out) {
    return rotate(n, mode, out, [](Word x) { return x; },
                  [](Word h, Word x) { return h * 33 + x; });
}
extern "C" bool run_rotate_owners(Word n, Word mode, Word *out) {
    return rotate(n, mode, out, [](Word x) { return Pair{std::unique_ptr<Word[]>(new Word[2]{x, x ^ 90}), 2}; },
                  [](Word h, const Pair& x) { return (h * 33 + x.data[0]) * 33 + x.data[1]; });
}
