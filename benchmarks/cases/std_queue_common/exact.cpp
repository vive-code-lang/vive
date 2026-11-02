#include <stdexcept>
#include "word_ring.hpp"

using namespace queue_control;
extern "C" bool queue_mark(Word);

template<class T> Word reserve(Word n, Word cap, Word pivot, Word extra, Word turns) {
    Ring<T> queue(cap);
    for (Word i = 0; i < pivot; ++i) queue.push_front(make<T>(pivot - i - 1));
    for (Word i = pivot; i < n; ++i) queue.push_back(make<T>(i));
    queue_mark(1);
    if (turns) {
        for (Word i = 0; i < turns; ++i) queue.push_back(queue.pop_front());
    } else queue.reserve_exact(n + extra);
    queue_mark(0);
    Word h = queue.capacity();
    while (queue.size()) {
        T item = queue.pop_back();
        if constexpr (std::is_same_v<T, Owner>) {
            if ((*item)[1] != (tag(item) ^ 90)) throw std::runtime_error("invalid owning payload");
        }
        h = h * 257 + tag(item);
    }
    return h;
}
extern "C" bool run_exact_word(Word n, Word c, Word p, Word e, Word t, Word *out) {
    *out = reserve<Word>(n, c, p, e, t); return true;
}
extern "C" bool run_exact_owner(Word n, Word c, Word p, Word e, Word t, Word *out) {
    *out = reserve<Owner>(n, c, p, e, t); return true;
}
