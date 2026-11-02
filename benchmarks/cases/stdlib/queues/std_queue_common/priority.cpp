#include "element.hpp"

using namespace queue_control;
struct Task { Word priority; Owner payload; };
static bool less(const Task &a, const Task &b) { return a.priority < b.priority; }

extern "C" bool run_priority(Word n, Word mask, Word action, Word target, Word *out) {
    std::vector<Task> tasks; tasks.reserve(n);
    for (Word i = 0; i < n; ++i) tasks.push_back({(7 * i + 3) & mask, make<Owner>(i)});
    if (action == 1) {
        if (target >= n) { *out = 2; return true; }
        std::nth_element(tasks.begin(), tasks.begin() + target, tasks.end(), less);
    } else std::sort(tasks.begin(), tasks.end(), less);
    Word h = 1, ids = 0;
    if (action == 2) {
        const Task key{target, make<Owner>(99)};
        const auto lo = std::lower_bound(tasks.begin(), tasks.end(), key, less) - tasks.begin();
        const auto hi = std::upper_bound(tasks.begin(), tasks.end(), key, less) - tasks.begin();
        const auto pos = std::lower_bound(tasks.begin(), tasks.end(), key, less) - tasks.begin();
        h = ((lo * 257 + hi) * 257 + pos) * 2 + (pos < n && tasks[pos].priority == target);
    }
    while (!tasks.empty()) {
        ids += tag(tasks.back().payload);
        if (action != 1 || tasks.size() - 1 == target) h = h * 33 + tasks.back().priority;
        tasks.pop_back();
    }
    *out = h ^ ids;
    return true;
}
