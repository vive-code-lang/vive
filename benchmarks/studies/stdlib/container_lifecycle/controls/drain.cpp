#include "items.hpp"

template<class Policy>
lifecycle::Word workload(lifecycle::Word n, lifecycle::Word mode) {
    using lifecycle::Word;
    typename Policy::Table table;
    table.reserve(n);
    if (mode != 6)
        for (Word i = 0; i < n; ++i) Policy::put(table, i);
    if (mode == 5)
        for (Word i = 0; i < n; i += 2) Policy::remove(table, i);

    const Word old = table.size();
    const Word limit = mode == 2 || mode == 5 ? n : mode == 3 ? 16 : mode == 4 ? n / 2 : 0;
    Word read = 0, sum = 0;
    bool valid = true;
    if (mode != 0) {
        auto it = table.begin();
        while (it != table.end() && read < limit) {
            const Word key = Policy::tag(*it);
            valid &= Policy::valid(*it) && key < n && (mode != 5 || key % 2 == 1);
            sum += key;
            ++read;
            it = table.erase(it);
        }
        valid &= table.size() == old - read;
        table.clear();
    }
    if (mode == 5)
        for (Word i = 0; i < n / 2; ++i) Policy::put(table, i);
    if (mode != 2 && mode != 5) sum = 0;
    Word h = 7;
    for (Word x : {old, read, Word(valid && table.bucket_count() >= n), sum, Word(table.size())})
        h = h * 33 + x;
    return h;
}

#include "hash_exports.hpp"
