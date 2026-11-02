#include "element.hpp"

using namespace queue_control;

template<class T> Word truncate_history(Word n, Word mode) {
    std::deque<T> queue;
    fill(queue, n, mode == 0 || mode == 2 ? 0 : n / 4, shuffled(0));
    Word refill = 0;
    if (mode == 2 || mode == 3 || mode == 5) queue.resize(n / 2);
    else if (mode == 4 || mode == 6) queue.clear();
    else if (mode == 7) queue.resize(n);
    if (mode == 5) refill = n - n / 2;
    if (mode == 6) refill = n;
    const Word h = 7 * 33 + queue.size();
    fill(queue, refill, 0, shuffled(n));
    return drain(queue, h);
}
extern "C" bool run_suffix_word(Word n, Word mode, Word *out) { *out = truncate_history<Word>(n, mode); return true; }
extern "C" bool run_suffix_owner(Word n, Word mode, Word *out) { *out = truncate_history<Owner>(n, mode); return true; }
