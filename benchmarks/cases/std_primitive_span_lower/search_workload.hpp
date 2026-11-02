// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <array>
#include <vector>

namespace {
using Word=std::uint64_t;
using Entry=bool(*)(const Word *,std::size_t,Word,Word *);
enum class Search { lower, upper, binary };

Word advance(Word &state) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return state;
}

bench::Sample search(void *symbol, const bench::Settings &s, Search kind) {
    const auto fn=reinterpret_cast<Entry>(symbol);
    bench::require(s.shape=="64" || s.shape=="4096","unknown sorted span");
    const std::size_t n=s.shape=="64" ? 64 : 4096;
    std::vector<Word> storage(n+2,UINT64_MAX);
    auto *data=storage.data()+1;
    for (std::size_t i=0;i<n;++i) data[i]=(i/3)*2;
    std::array<Word,1024> keys;
    Word state=82733;
    for (auto &key:keys) {
        for (int j=0;j<5;++j) advance(state);
        key=advance(state)%(2*(n/3+1));
    }
    const auto original=storage;
    auto verify=[&](const Word *view,std::size_t len,Word key) {
        std::size_t i=0;
        while (i<len && (kind==Search::upper ? view[i]<=key : view[i]<key)) ++i;
        const bool hit=kind!=Search::binary || (i<len && view[i]==key);
        Word out=UINT64_MAX;
        bench::require(fn(view,len,key,&out)==hit && out==(hit ? i : UINT64_MAX),"wrong duplicate search boundary or miss write");
    };
    for (Word key:keys) verify(data,n,key);
    verify(nullptr,0,0);
    verify(data+1,n-1,0);
    verify(data,n,UINT64_MAX);
    Word out=173;
    bench::require(!fn(nullptr,1,0,&out) && !fn(data,SIZE_MAX/8+1,0,&out) &&
                   !fn(reinterpret_cast<const Word *>(reinterpret_cast<const unsigned char *>(data)+1),1,0,&out) &&
                   !fn(data,n,0,data+n-1) && !fn(data,n,0,nullptr) && out==173 && storage==original,
                   "sorted span admission or caller memory changed");
    return bench::measure(s,[&](Word i) {
        Word pos=UINT64_MAX;
        const bool ok=fn(data,n,keys[i & 1023],&pos);
        return pos+17*ok;
    });
}
}
