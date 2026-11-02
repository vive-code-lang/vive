#include "items.hpp"
#include <algorithm>
#include <limits>

template<class Policy>
lifecycle::Word workload(lifecycle::Word n, lifecycle::Word mode) {
    using lifecycle::Word;
    typename Policy::Table table;
    if (mode != 1) table.reserve(mode == 3 || mode == 4 ? 4 * n : n);
    if (mode == 1) table.reserve(n);
    for (Word i = 0; i < n; ++i) Policy::put(table, i);
    if (mode >= 2 && mode <= 4)
        for (Word i = 0; i < n; i += 2) Policy::remove(table, i);

    const Word live = table.size();
    Word expected = live;
    if (mode == 2 || mode == 5) {
        expected += mode == 2 ? 2 * n : 0;
        if (expected > table.bucket_count()) table.reserve(expected);
    } else if (mode == 3 || mode == 4 || mode == 6) {
        const Word minimum = mode == 6 ? std::numeric_limits<Word>::max() : mode == 4 ? n : 0;
        if (mode == 4) expected = n;
        const Word capacity = std::max(live, minimum);
        if (capacity < table.bucket_count()) table.rehash(capacity);
    }
    return ((7 * 33 + live) * 33 + (table.bucket_count() >= expected)) * 33 + table.size();
}

#include "hash_exports.hpp"
