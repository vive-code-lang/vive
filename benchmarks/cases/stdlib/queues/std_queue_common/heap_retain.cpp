#include "element.hpp"

using namespace queue_control;

template<class T> Word retain(Word n, Word mode) {
    std::vector<T> heap; heap.reserve(n);
    const auto less = [](const T &a, const T &b) { return tag(a) < tag(b); };
    for (Word i = 0; i < n; ++i) heap.push_back(make<T>(i * 2654435761ULL + 97));
    std::make_heap(heap.begin(), heap.end(), less);
    if (mode) {
        const auto end = std::remove_if(heap.begin(), heap.end(), [mode](const T &item) {
            const Word value = tag(item);
            switch (mode) {
                case 1: return false;
                case 2: return true;
                case 3: return (value & 1) != 0;
                case 4: return (value & 63) == 0;
                default: return (value & 63) != 0;
            }
        });
        if (end != heap.end()) {
            heap.erase(end, heap.end());
            std::make_heap(heap.begin(), heap.end(), less);
        }
    }
    return heap.size() * 33 + (heap.empty() ? 0 : tag(heap.front()));
}
extern "C" bool run_retain_word(Word n, Word mode, Word *out) { *out = retain<Word>(n, mode); return true; }
extern "C" bool run_retain_owner(Word n, Word mode, Word *out) { *out = retain<Owner>(n, mode); return true; }
