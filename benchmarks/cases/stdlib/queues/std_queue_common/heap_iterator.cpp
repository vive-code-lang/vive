#include "element.hpp"

using namespace queue_control;

extern "C" bool run_heap_iterator(Word n, Word plan, Word fork, Word rank, Word *out) {
    std::vector<Owner> heap; heap.reserve(n);
    const auto less = [](const Owner &a, const Owner &b) { return tag(a) < tag(b); };
    for (Word i = 0; i < n; ++i) {
        heap.push_back(make<Owner>((i * 37 + 19) & 255));
        std::push_heap(heap.begin(), heap.end(), less);
    }
    struct Cursor { Word first, last; };
    Cursor original{0, n}, clone{0, n};
    for (Word i = 0; i <= rank; ++i) {
        if (i == fork) clone = original;
        const Word code = plan >> (2 * (i & 31));
        Cursor &cursor = i >= fork && (code & 2) ? clone : original;
        Word value = 0;
        if (cursor.first < cursor.last) {
            const Word at = code & 1 ? --cursor.last : cursor.first++;
            value = (Word(1) << 63) | (tag(heap[at]) << 16);
        }
        if (i == rank) *out = value | (cursor.last - cursor.first);
    }
    return true;
}
