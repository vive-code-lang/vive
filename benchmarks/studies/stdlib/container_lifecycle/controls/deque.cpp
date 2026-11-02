#include "items.hpp"
#include <algorithm>
#include <deque>

template<class Item>
lifecycle::Word workload(lifecycle::Word n, lifecycle::Word mode) {
    using lifecycle::Word;
    std::deque<typename Item::Value> ring;
    const Word pivot = n / 2, quarter = n / 4;
    for (Word i = 0; i < n; ++i) {
        if (i < pivot) ring.push_front(Item::key(i));
        else ring.push_back(Item::key(i));
    }
    Word h = 7;
    if (mode != 0) {
        const Word first = mode == 1 ? 0 : mode == 3 ? pivot : quarter;
        const Word end = mode == 1 ? n : mode == 2 ? pivot : mode == 7 ? quarter : n - quarter;
        const Word take = std::min(end - first, mode == 6 ? 0 : mode == 5 ? 16 : n);
        Word front = first, back = end;
        for (Word i = 0; i < take; ++i) {
            const Word slot = mode == 3 || (mode == 4 && i % 2) ? --back : front++;
            auto item = std::move(ring[slot]);
            h = h * 33 + Item::tag(item);
        }
        ring.erase(ring.begin() + first, ring.begin() + end);
    }
    h = h * 33 + ring.size();
    while (!ring.empty()) {
        auto item = std::move(ring.front());
        ring.pop_front();
        h = h * 33 + Item::tag(item);
    }
    return h;
}

extern "C" bool run_drain_word(lifecycle::Word n, lifecycle::Word mode, lifecycle::Word *out) {
    *out = workload<lifecycle::Words>(n, mode);
    return true;
}
extern "C" bool run_drain_owner(lifecycle::Word n, lifecycle::Word mode, lifecycle::Word *out) {
    *out = workload<lifecycle::Owners>(n, mode);
    return true;
}
