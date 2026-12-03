// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <cstring>
#include <vector>

namespace bench {
using Bytes = std::vector<uint8_t>;
using Row = bool (*)(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t);

static void put(Bytes &dst, size_t i, double x) {
    uint64_t bits;
    std::memcpy(&bits,&x,8);
    for (unsigned k = 0; k < 8; ++k) dst[8*i+k] = bits >> (8*k);
}

Sample exercise(void *symbol, const Settings &s) {
    auto row = reinterpret_cast<Row>(symbol);
    size_t n = std::stoul(std::string(s.shape)), base = 8*n+1;
    Bytes a(8*n), b(8*n), dst(base+4*n,173), expected = dst;
    for (size_t i = 0; i < n; ++i) {
        double x = static_cast<int>((s.seed + 17*i) % 1024) - 512.25;
        double y = 3 + (s.seed + i) % 31;
        put(a,i,x);
        put(b,i,y);
        put(expected,i,x/y);
        for (unsigned k = 0; k < 4; ++k) expected[base+4*i+k] = a[8*i+7-k];
    }
    auto run = [&](size_t size) { return row(a.data(),a.size(),b.data(),b.size(),dst.data(),size,n,base); };
    auto partial = expected;
    std::fill(partial.end()-4,partial.end(),173);
    require(!run(dst.size()-1) && dst == partial, "partial ratio row");
    require(run(dst.size()) && dst == expected, "complete ratio row");
    return measure(s, [&](uint64_t) {
        require(run(dst.size()), "timed ratio row");
        return dst.front() + dst[base];
    });
}
}
