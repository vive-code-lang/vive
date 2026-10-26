#include <algorithm>
#include <cstdint>
#include <iterator>
#include <utility>
#include <vector>

namespace {
using Word = std::uint64_t;
using Owner = std::vector<Word>;
Word fold(Word h, Word x) { return h * 33 + x; }

template<class T, class Make, class Read>
bool run(Word n, Word mode, Make make, Read read, Word *out) {
    Word split = mode == 0 ? n / 2 : mode == 1 ? n - n / 64 : n / 64;
    auto build = [&](Word first, Word end, Word cap) {
        std::vector<T> a;
        a.reserve(cap);
        for (Word i = first; i < end; ++i) a.push_back(make((i * 2654435761 + 109) & (n - 1)));
        std::make_heap(a.begin(), a.end());
        return a;
    };
    auto a = build(0, split, mode == 3 ? n : split), b = build(split, n, n - split);
    if (a.size() < b.size()) a.swap(b);
    a.insert(a.end(), std::make_move_iterator(b.begin()), std::make_move_iterator(b.end()));
    b.clear();
    std::make_heap(a.begin(), a.end());
    Word h = b.size();
    for (Word i = 0; i < 16 && !a.empty(); ++i) {
        std::pop_heap(a.begin(), a.end());
        h = read(h, a.back());
        a.pop_back();
    }
    *out = h;
    return true;
}
}

extern "C" bool run_append_words(Word n, Word mode, Word *out) {
    return run<Word>(n, mode, [](Word x) { return x; }, fold, out);
}
extern "C" bool run_append_owners(Word n, Word mode, Word *out) {
    return run<Owner>(n, mode, [](Word x) { return Owner{x, x ^ 90}; },
        [](Word h, const Owner &x) { return fold(fold(h, x[0]), x[1]); }, out);
}
