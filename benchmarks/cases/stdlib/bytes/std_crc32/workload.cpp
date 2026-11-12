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
    const bool whole=s.shape.substr(0,6)=="whole-";
    const size_t n=std::stoul(std::string(whole ? s.shape.substr(6) : s.shape));
    const auto initial=[&](uint64_t k) { return whole ? uint64_t{0xffffffff} : s.seed+k; };
    std::vector<uint8_t> bytes(n+1);
    uint64_t r=s.seed;
    for (auto &b:bytes) { r=r*6364136223846793005ULL+1; b=static_cast<uint8_t>(r>>56); }
    const uint8_t *data=bytes.data()+1;
    for (size_t len:std::array<size_t,4>{0,15,16,n}) {
        uint32_t expected=static_cast<uint32_t>(initial(0));
        for (size_t i=0;i<len;++i) {
            expected^=data[i];
            for (unsigned b=0;b<8;++b)
                expected=(expected>>1)^((expected&1)?0xedb88320u:0u);
        }
        uint64_t value=0;
        require(update(data,len,initial(0),&value) && value==expected,"CRC32 polynomial or continuation");
    }
    return measure(s,[&](uint64_t k) {
        uint64_t value;
        require(update(data,n,initial(k),&value),"CRC32 update refused");
        return value;
    });
}
}
