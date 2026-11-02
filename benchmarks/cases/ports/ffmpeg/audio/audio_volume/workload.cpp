// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <vector>
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    using W=std::uint64_t; using B=std::uint8_t;
    const auto run=reinterpret_cast<bool(*)(B*,size_t,W,W*)>(symbol);
    const W gain=settings.shape=="q8-384"?384:65536;
    std::vector<B> input(8192),expected(input.size()),dst(input.size()+4,0xbc);
    for(size_t i=0;i<input.size()/2;++i){
        const auto x=std::int16_t(40503*(i+settings.seed)+17);
        input[2*i]=x; input[2*i+1]=std::uint16_t(x)>>8;
        const auto scaled=std::int64_t(x)*std::int64_t(gain)+128;
        const auto rounded=scaled>=0 ? scaled/256 : -((-scaled+255)/256);
        const auto clipped=std::clamp<std::int64_t>(rounded,-32768,32767);
        expected[2*i]=clipped; expected[2*i+1]=std::uint16_t(clipped)>>8;
    }
    W written=3;
    require(!run(dst.data(),input.size()-1,gain,&written) && written==3,"odd plane accepted");
    require(!run(dst.data(),input.size(),W(INT32_MAX)+1,&written) && written==3,"gain range accepted");
    require(std::all_of(dst.begin(),dst.end(),[](B x){return x==0xbc;}),"refused plane modified");
    std::copy(input.begin(),input.end(),dst.begin());
    require(run(dst.data(),input.size(),gain,&written)&&written==input.size(),"wrong scaled extent");
    require(std::equal(expected.begin(),expected.end(),dst.begin()),"scaled samples differ");
    require(std::all_of(dst.begin()+written,dst.end(),[](B x){return x==0xbc;}),"plane guard overwritten");
    return measure(settings,[&](W i){
        // FFmpeg supplies a fresh writable frame. Include the same input reset in every arm.
        std::copy(input.begin(),input.end(),dst.begin());
        run(dst.data(),input.size(),gain,&written);
        return written+dst[i%written];
    });
}
