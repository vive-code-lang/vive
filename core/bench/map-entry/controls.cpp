#include "../owned-collections/word_hash.h"
#include <unordered_map>
#include <vector>

namespace {
using Word = std::uint64_t;
using Pair = std::vector<Word>;
[[gnu::noinline]] Pair pair(Word x) { return {x, x ^ 90}; }
Word observe(Word h, const Pair &item) { return (h * 33 + item[0]) * 33 + item[1]; }
Word rank(Word n, Word mode, Word i) {
    return mode & 1 ? (i * 2654435761 + 109) & (n - 1) : i;
}

bool run(Word n, Word mode, Word hits, Word *output) {
    std::unordered_map<Pair,Pair,OwnerHash> map;
    if (mode & 2) map.reserve(n);
    Word h = 0;
    for (Word i = 0; i < n; ++i) {
        if (!map.try_emplace(pair(rank(n,mode,i)),pair(i)).second) return false;
    }
    for (Word i = 0; i < n; ++i) {
        Pair key = pair(rank(n,mode,i) + (i % 4 < hits ? 0 : n));
        auto it = map.find(key);
        if (it == map.end()) h = observe(h,key);
        else {
            Pair().swap(key);
            h = observe(observe(h,it->first),it->second);
            it->second = pair(n+i);
        }
    }
    for (Word i = 0; i < n; ++i) {
        Pair query = pair(i);
        auto entry = map.extract(query);
        if (entry.empty()) return false;
        Pair().swap(query);
        h = observe(observe(h,entry.key()),entry.mapped());
    }
    *output = h;
    return true;
}
}

extern "C" bool run_entry_hits(Word n, Word mode, Word *out) { return run(n,mode,3,out); }
extern "C" bool run_entry_misses(Word n, Word mode, Word *out) { return run(n,mode,1,out); }
