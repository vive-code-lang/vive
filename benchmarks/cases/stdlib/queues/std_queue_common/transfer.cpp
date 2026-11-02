#include "element.hpp"
#include <iterator>

using namespace queue_control;

// std::deque grows segmented storage on demand; it has no reserve operation.
template<class T> Word transfer(Word n, Word mode) {
    Word left = n, right = 0;
    if (mode >= 1 && mode <= 4) {
        left = mode == 4 ? n / 8 : n / 2;
        right = n - left;
    } else if (mode == 8) left = n / 2 - n / 8;
    std::deque<T> a, b;
    fill(a, left, left / 4, shuffled(0));
    fill(b, right, right - right / 4, shuffled(left));
    if (mode >= 2 && mode <= 4) {
        a.insert(a.end(), std::make_move_iterator(b.begin()), std::make_move_iterator(b.end()));
        b.clear();
    } else if (mode >= 5 && mode <= 7) {
        const Word at = mode == 5 ? n / 2 : mode == 6 ? 0 : n;
        b.insert(b.end(), std::make_move_iterator(a.begin() + at), std::make_move_iterator(a.end()));
        a.erase(a.begin() + at, a.end());
    } else if (mode == 8) fill(a, n - left, 0, shuffled(left));
    const Word h = drain(b, 7 * 33 + b.size());
    return drain(a, h * 33 + a.size());
}
extern "C" bool run_ring_word(Word n, Word mode, Word *out) { *out = transfer<Word>(n, mode); return true; }
extern "C" bool run_ring_owner(Word n, Word mode, Word *out) { *out = transfer<FixedOwner>(n, mode); return true; }
