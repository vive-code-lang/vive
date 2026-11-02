#include "element.hpp"
#include <list>

using namespace queue_control;
extern "C" bool queue_mark(Word);

extern "C" bool run_clear(Word n, Word mode, Word holes, Word *out) {
    std::list<FixedOwner> list;
    const auto fill = [&](Word first, Word end) {
        for (Word i = first; i < end; ++i) {
            if (i & mode) list.push_front(make<FixedOwner>(i)); else list.push_back(make<FixedOwner>(i));
        }
    };
    fill(0, n);
    Word h = n, half = holes ? n / 2 : 0;
    for (Word i = 0; i < half; ++i) {
        auto &item = i & 1 ? list.back() : list.front();
        for (Word v : *item) h = h * 33 + v;
        if (i & 1) list.pop_back(); else list.pop_front();
    }
    fill(n, n + half);
    queue_mark(1); list.clear(); queue_mark(0);
    *out = h * 33 + list.empty(); return true;
}
