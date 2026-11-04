// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstdint>
#include <vector>
#include <string>

namespace bench {
Sample exercise(void *symbol, const Settings &s) {
    using Update=bool (*)(const uint8_t *,size_t,uint64_t,uint64_t *);
    auto update=reinterpret_cast<Update>(symbol);
    const size_t n=std::stoul(std::string(s.shape));
    std::vector<uint8_t> bytes(n+1);
    uint64_t r=s.seed;
    for (auto &b:bytes) { r=r*6364136223846793005ULL+1; b=static_cast<uint8_t>(r>>56); }
    const uint8_t *data=bytes.data()+1;
    for (size_t len:std::array<size_t,4>{0,15,16,n}) {
        uint32_t expected=static_cast<uint32_t>(s.seed);
        for (size_t i=0;i<len;++i) {
            expected^=data[i];
            for (unsigned b=0;b<8;++b)
                expected=(expected>>1)^((expected&1)?0xedb88320u:0u);
        }
        uint64_t value=0;
        require(update(data,len,s.seed,&value) && value==expected,"CRC32 polynomial or continuation");
    }
    return measure(s,[&](uint64_t k) {
        uint64_t value;
        require(update(data,n,s.seed+k,&value),"CRC32 update refused");
        return value;
    });
}
}
