#include <algorithm>
#include <cstdint>
#include <vector>

using Word = std::uint64_t;

template<class Make, class Fold>
bool incremental(Word n, Word mode, Word *out, Make make, Fold fold) {
    std::vector<decltype(make(Word{}))> heap;
    heap.reserve(n);
    for (Word i = 0; i < n; ++i) {
        const Word rank = mode == 0 ? (i * 2654435761 + 109) & (n - 1) : mode == 1 ? i
                        : mode == 2 ? n - 1 - i : ((i * 2654435761) >> 8) & 31;
        heap.push_back(make(rank));
        std::push_heap(heap.begin(), heap.end());
    }
    Word h = 0;
    for (Word i = 0; i < 16 && !heap.empty(); ++i) {
        std::pop_heap(heap.begin(), heap.end());
        h = fold(h, heap.back()); heap.pop_back();
    }
    *out = h;
    return true;
}
extern "C" bool run_incremental_words(Word n, Word mode, Word *out) {
    return incremental(n, mode, out, [](Word v) { return v; }, [](Word h, Word v) { return h * 33 + v; });
}
extern "C" bool run_incremental_owners(Word n, Word mode, Word *out) {
    return incremental(n, mode, out, [](Word v) { return std::vector<Word>{v, v ^ 90}; },
                       [](Word h, const auto &v) { return (h * 33 + v[0]) * 33 + v[1]; });
}
