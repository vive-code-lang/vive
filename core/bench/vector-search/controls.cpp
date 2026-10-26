#include <algorithm>
#include <cstdint>
#include <vector>

namespace {
using Word = std::uint64_t;

template<class T, class Make>
bool run(Word n, Word mode, Make key, Word *out) {
    std::vector<T> data, queries;
    data.reserve(n);
    queries.reserve(n);
    for (Word i = 0; i < n; ++i) {
        const Word r = 2 * (i / 3);
        data.push_back(key(r));
        queries.push_back(key(r + (i & 1)));
    }
    Word h = 0;
    for (Word i = 0; i < n; ++i) {
        const Word idx = (mode & 1) ? (i * 2654435761 + 109) & (n - 1) : i;
        auto first = data.begin(), end = data.end();
        if (mode >= 2) {
            first += idx < 32 ? 0 : idx - 32;
            end = data.begin() + std::min(n, idx + 33);
        }
        const auto& query = queries[idx];
        auto it = i % 3 == 1 ? std::upper_bound(first,end,query)
                             : std::lower_bound(first,end,query);
        const bool found = i % 3 == 2 && it != end && *it == query;
        h = (h*33 + static_cast<Word>(it-data.begin()))*33 + found;
    }
    *out = h;
    return true;
}
}
extern "C" bool run_search_words(Word n, Word mode, Word *out) {
    return run<Word>(n, mode, [](Word x) { return x; }, out);
}
extern "C" bool run_search_owners(Word n, Word mode, Word *out) {
    using Owner = std::vector<Word>;
    return run<Owner>(n, mode, [](Word x) { return Owner{x, x ^ 90}; }, out);
}
