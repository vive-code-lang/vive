#include "element.hpp"

using namespace queue_control;

template<class T> Word search(Word n, Word mode) {
    const Word pivot = mode & 1 ? n / 4 : 0;
    std::deque<T> queue;
    fill(queue, n, pivot, [pivot](Word i) { return 2 * ((i < pivot ? pivot - i - 1 : i) / 4); });
    std::vector<T> queries;
    if (mode >= 2 && mode < 6) {
        queries.reserve(n);
        for (Word i = 0; i < n; ++i) queries.push_back(make<T>(2 * (i / 4) + (i & 1)));
    }
    Word h = 7;
    for (Word i = 0; mode >= 2 && i < n; ++i) {
        const Word index = mode < 4 ? i : (i * 2654435761ULL + 109) & (n - 1);
        const T &key = mode < 6 ? queries[index] : queue[index];
        const auto less = [](const T &a, const T &b) { return tag(a) < tag(b); };
        const auto at = i % 3 == 1 ? std::upper_bound(queue.begin(), queue.end(), key, less)
                                  : std::lower_bound(queue.begin(), queue.end(), key, less);
        const bool found = i % 3 == 2 && at != queue.end() && tag(*at) == tag(key);
        h = (h * 33 + (at - queue.begin())) * 33 + found;
    }
    while (!queries.empty()) { h = h * 33 + tag(queries.back()); queries.pop_back(); }
    return drain(queue, h);
}
extern "C" bool run_search_word(Word n, Word mode, Word *out) { *out = search<Word>(n, mode); return true; }
extern "C" bool run_search_owner(Word n, Word mode, Word *out) { *out = search<Owner>(n, mode); return true; }
