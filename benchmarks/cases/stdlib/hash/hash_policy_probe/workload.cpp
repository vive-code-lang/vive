// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"

namespace bench {
using Word = std::uint64_t;
using Kernel = bool (*)(Word,Word,Word,Word,Word,Word *);

static Word expected(Word count, Word seed, bool collision) {
    Word h = 7;
    for (Word i = 0; i < count; ++i) {
        const Word key = 31*i+7;
        h = (h*33 + key)*33 + key;
    }
    Word digest = seed, key = 23;
    for (unsigned i = 0; i < sizeof(key); ++i) {
        digest ^= key & 255;
        digest = ((digest << 9) | (digest >> 55))*1099511628211ULL;
        key >>= 8;
    }
    return h*33 + (collision ? 31 : digest);
}

Sample exercise(void *symbol, const Settings &s) {
    auto run = reinterpret_cast<Kernel>(symbol);
    const bool collision = s.shape == "constant";
    const Word mode = collision ? 3 : 2;
    constexpr Word count = 256;
    Word out;
    require(run(mode,count,s.seed,count,1,&out) && out == expected(count,s.seed,collision), "policy chain history");
    return measure(s,[&](Word i) {
        require(run(mode,count,s.seed+i,count,1,&out), "policy chain refused");
        return out;
    });
}
}
