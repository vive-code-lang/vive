#include "element.hpp"

using namespace queue_control;

template<class T> Word drain_heap(Word n, Word mode) {
    std::vector<T> heap;
    heap.reserve(n);
    const auto less = [](const T &a, const T &b) { return tag(a) < tag(b); };
    const auto build = [&](Word count) {
        for (Word i = 0; i < count; ++i) {
            heap.push_back(make<T>(count - i));
            std::push_heap(heap.begin(), heap.end(), less);
        }
    };
    build(n);
    Word h = 7;
    if (mode) {
        const Word limit = mode == 4 ? 0 : mode == 5 ? std::min<Word>(n, 16) : mode == 6 ? n / 2 : n;
        Word front = 0, back = n;
        for (Word i = 0; i < limit; ++i) {
            T value = std::move(heap[mode == 2 || (mode != 1 && (i & 1)) ? --back : front++]);
            h = h * 33 + tag(value);
        }
        heap.clear();
        if (mode == 7) build(n / 2);
    }
    return h * 33 + heap.size();
}
extern "C" bool run_drain_word(Word n, Word mode, Word *out) { *out = drain_heap<Word>(n, mode); return true; }
extern "C" bool run_drain_owner(Word n, Word mode, Word *out) { *out = drain_heap<Owner>(n, mode); return true; }
