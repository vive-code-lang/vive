#include <array>
#include <cstdint>
#include <map>
#include <memory>

using Word=std::uint64_t;
using Payload=std::array<Word,2>;

// Adapted from f850b4edc:core/bench/btree-bounds/controls.cpp.
extern "C" bool cpp_std_btree_bounds(Word n, Word, Word *out) {
    constexpr Word mixed = 1, passes = 2;
    auto key=[n](Word i){return i+1==n?UINT64_MAX:3*i;};
    std::map<Word,std::unique_ptr<Payload>> tree;
    auto put=[&tree](Word k){tree.emplace(k,std::make_unique<Payload>(Payload{k,k^90}));};
    for (Word i=0;i<n;++i) put(key(i&1?n-i/2-1:i/2));
    for (Word i=1;i<n;i+=3) tree.erase(key(i));
    for (Word i=1;i<n;i+=6) put(3*i+1);
    Word h=7;
    for (Word pass=0;pass<passes;++pass) for (Word i=0;i<n;++i) {
        Word rank=i+7*pass,flags=i&3;
        if (mixed) rank=rank*2654435761+109;
        Word q=(i&63)==63?UINT64_MAX:3*(rank&(n-1))+flags;
        bool reverse=flags&2,strict=flags&1;
        auto it=reverse!=strict?tree.upper_bound(q):tree.lower_bound(q);
        h*=33;
        if (reverse) {
            if (it==tree.begin()) continue;
            --it;
        } else if (it==tree.end()) continue;
        auto &row=*it->second;
        h=((h+it->first)*33+row[0])*33+row[1];
    }
    *out=h;
    return true;
}
