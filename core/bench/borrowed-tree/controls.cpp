#include <cstdint>
#include <map>
#include <set>
#include <vector>

namespace {
using Word = std::uint64_t;
using Key = std::vector<Word>;
Word rank(Word n, Word mode, Word i, bool probe) {
    Word k = (mode&1) ? (i*2654435761 + 109) & (n-1) : i;
    Word hits = mode<2 ? 3 : 1;
    return 2*k + (probe && (i&3)>=hits);
}
// Materialize every temporary query owner, including misses.
[[gnu::noinline]] Key pair(Word x) { return {x,x^90}; }
Word fold(Word h, Word x) { return h*33+x; }
Word observe(Word h, const Key& x) { return fold(fold(h,x[0]),x[1]); }
}

extern "C" bool run_borrowed_map(Word n, Word mode, Word *out) {
    std::map<Key,Key> tree;
    for (Word i=0; i<n; ++i)
        if (!tree.emplace(pair(rank(n,mode,i,false)),pair(i)).second) return false;
    Word h=0;
    for (Word i=0; i<n; ++i) {
        Key query=pair(rank(n,mode,i,true));
        auto it=tree.find(query);
        Key().swap(query);
        if (it==tree.end()) { h=fold(h,0); continue; }
        h=fold(h,1);
        if (!(i&1)) h=observe(h,it->first);
        h=observe(h,it->second);
    }
    *out=h;
    return true;
}

extern "C" bool run_borrowed_set(Word n, Word mode, Word *out) {
    std::set<Key> tree;
    for (Word i=0; i<n; ++i)
        if (!tree.insert(pair(rank(n,mode,i,false))).second) return false;
    Word h=0;
    for (Word i=0; i<n; ++i) {
        Key query=pair(rank(n,mode,i,true));
        auto it=tree.find(query);
        Key().swap(query);
        h=it==tree.end() ? fold(h,0) : observe(fold(h,1),*it);
    }
    *out=h;
    return true;
}
