#include <cstdint>
#include <map>
#include <vector>

namespace {
using Word = std::uint64_t;
using Pair = std::vector<Word>;

Word index(Word n, Word mode, Word i) {
    return mode ? (i * 2654435761 + 109) & (n - 1) : i;
}
// The control includes an independently allocated query even when lookup misses.
[[gnu::noinline]] Pair pair(Word rank) { return {rank, rank ^ 90}; }
Word observe(Word h, const Pair& data) { return (h * 33 + data[0]) * 33 + data[1]; }

bool run(Word n, Word mode, Word hits, Word *output) {
    std::map<Pair, Pair> tree;
    Word h = 0;
    for (Word i = 0; i < n; ++i) {
        Pair key = pair(index(n, mode, i));
        auto pos = tree.lower_bound(key);
        if (pos != tree.end() && !tree.key_comp()(key, pos->first)) return false;
        tree.emplace_hint(pos, std::move(key), pair(i));
    }
    for (Word i = 0; i < n; ++i) {
        Pair key = pair(index(n, mode, i) + ((i & 3) < hits ? 0 : n));
        auto pos = tree.lower_bound(key);
        if (pos == tree.end() || tree.key_comp()(key, pos->first)) {
            h = observe(h, key);
        } else {
            Pair().swap(key);
            h = observe(observe(h, pos->first), pos->second);
            pos->second = pair(n + i);
        }
    }
    while (!tree.empty()) {
        auto entry = tree.extract(tree.begin());
        h = observe(observe(h, entry.key()), entry.mapped());
    }
    *output = h;
    return true;
}
}

extern "C" bool run_entry_hits(Word n, Word mode, Word *out) { return run(n, mode, 3, out); }
extern "C" bool run_entry_misses(Word n, Word mode, Word *out) { return run(n, mode, 1, out); }
