// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
namespace video {
template<class Reset,class Call>
bench::Sample batches(const bench::Settings &settings,size_t size,Reset reset,Call call) {
    uint64_t elapsed=0,checksum=0;
    auto run=[&](uint64_t calls,bool timed) {
        for(uint64_t first=0;first<calls;first+=size){
            size_t n=std::min<uint64_t>(size,calls-first);
            for(size_t j=0;j<n;++j)reset(j,first+j+settings.seed);
            auto start=std::chrono::steady_clock::now();
            for(size_t j=0;j<n;++j)checksum+=call(j);
            if(timed)elapsed+=std::chrono::duration_cast<std::chrono::nanoseconds>(
                std::chrono::steady_clock::now()-start).count();
        }
    };
    run(std::min<uint64_t>(settings.calls,64),false);
    run(settings.calls,true);
    return {elapsed,checksum};
}
}
