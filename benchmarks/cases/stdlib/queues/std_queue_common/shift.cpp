#include "element.hpp"

using namespace queue_control;

template<class T> Word shift(Word n, Word plan) {
    std::deque<T> queue;
    fill(queue, n, n / 4, [](Word i) { return i + 1; });
    const bool insert = plan & 8;
    const Word mode = plan & 7;
    for (Word i = 0; mode && i < std::min<Word>(n, 64); ++i) {
        const Word last = n - 1;
        const bool back = mode == 2 ? false : mode == 3 ? true : i & 1;
        const Word near = std::min<Word>(i & 7, last);
        Word index;
        switch (mode) {
            case 1: index = back ? last : 0; break;
            case 2: index = near; break;
            case 3: index = last - near; break;
            case 4: index = n / 2; break;
            default: index = (4099 * i + 17) & last;
        }
        if (insert) {
            T item = take(queue, back);
            queue.insert(queue.begin() + index, std::move(item));
        } else {
            T item = std::move(queue[index]);
            queue.erase(queue.begin() + index);
            if (back) queue.push_front(std::move(item)); else queue.push_back(std::move(item));
        }
    }
    return drain(queue);
}
extern "C" bool run_shift_word(Word n, Word mode, Word *out) { *out = shift<Word>(n, mode); return true; }
extern "C" bool run_shift_owner(Word n, Word mode, Word *out) { *out = shift<Owner>(n, mode); return true; }
