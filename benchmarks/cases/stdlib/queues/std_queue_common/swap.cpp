#include "element.hpp"

using namespace queue_control;

template<class T> Word swap_history(Word n, Word mode) {
    std::deque<T> queue;
    fill(queue, n, n / 4, [](Word i) { return i + 1; });
    const Word mask = n - 1;
    for (Word i = 0; mode && i < n; ++i) {
        Word index = (13 * i + 7) & mask;
        if (mode == 1 || mode == 2) {
            std::swap(queue[index], queue[mode == 1 ? mask - index : index]);
        } else if (mode == 7) {
            if (n < queue.size()) queue.pop_back();
        } else {
            const bool back = mode == 4 || (mode >= 5 && (i & 1));
            const Word end = back ? mask : 0;
            if (mode == 6) index = end;
            std::swap(queue[index], queue[end]);
            T item = take(queue, back);
            if (back) queue.push_front(std::move(item)); else queue.push_back(std::move(item));
        }
    }
    return drain(queue);
}
extern "C" bool run_swap_word(Word n, Word mode, Word *out) { *out = swap_history<Word>(n, mode); return true; }
extern "C" bool run_swap_owner(Word n, Word mode, Word *out) { *out = swap_history<Owner>(n, mode); return true; }
