#include <algorithm>
#include <cstdint>
#include <vector>

namespace {
using Word = std::uint64_t;
using Owner = std::vector<Word>;
Word rank(Word n, Word i, Word mode) {
    switch (mode) {
    case 0: return (i * 2654435761 + 109) & (n - 1);
    case 1: return i;
    case 2: return n - 1 - i;
    default: return ((i * 2654435761) >> 8) & 31;
    }
}
Word word(Word x) { return x; }
Owner owner(Word x) { return {x, x ^ 90}; }
Word fold(Word h, Word x) { return h * 33 + x; }
Word read_owner(Word h, const Owner& x) { return fold(fold(h, x[0]), x[1]); }

template<class T, class Key, class Read>
bool run(Word n, Word mode, bool sorted, Key key, Read read, Word *out) {
    std::vector<T> values;
    values.reserve(n);
    for (Word i = 0; i < n; ++i) values.push_back(key(rank(n, i, mode)));
    std::make_heap(values.begin(), values.end());
    Word h = 0;
    if (sorted) {
        std::sort_heap(values.begin(), values.end());
        while (!values.empty()) {
            h = read(h, values.back());
            values.pop_back();
        }
    } else {
        for (Word i = 0; i < 16 && !values.empty(); ++i) {
            std::pop_heap(values.begin(), values.end());
            h = read(h, values.back());
            values.pop_back();
        }
    }
    *out = h;
    return true;
}
}

extern "C" bool run_heap_build_words(Word n, Word mode, Word *out) {
    return run<Word>(n, mode, false, word, fold, out);
}
extern "C" bool run_heap_sorted_words(Word n, Word mode, Word *out) {
    return run<Word>(n, mode, true, word, fold, out);
}
extern "C" bool run_heap_build_owners(Word n, Word mode, Word *out) {
    return run<Owner>(n, mode, false, owner, read_owner, out);
}
extern "C" bool run_heap_sorted_owners(Word n, Word mode, Word *out) {
    return run<Owner>(n, mode, true, owner, read_owner, out);
}
