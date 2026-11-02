#include "element.hpp"

using namespace queue_control;

extern "C" bool run_window(Word n, Word width, Word seed, Word, Word *out) {
    std::deque<FixedOwner> queue;
    for (Word id = 0; id < n; ++id) {
        queue.push_back(make<FixedOwner>(id));
        if (id >= seed && queue.size() > width) queue.pop_front();
    }
    Word h = 7 * 33 + queue.size();
    while (!queue.empty()) {
        auto item = take(queue, false);
        h = (33 * h + (*item)[0]) * 33 + (*item)[1];
    }
    *out = h; return true;
}
