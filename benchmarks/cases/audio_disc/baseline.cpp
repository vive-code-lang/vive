// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstddef>
#include <cstdint>
using B=std::uint8_t;using W=std::uint64_t;
extern "C" bool cpp_audio_disc(const B *src,size_t n,B *dst,size_t cap,W bd,W encode,W bits,W channels,W *written){
    if(bd>1||encode>1||(bits!=16&&bits!=24)||(channels!=2&&channels!=6))return false;
    const size_t native=bits==16?2:4,wire=bits/8,lanes=bd?channels:(bits==24?4:1);
    size_t from=lanes*(encode?native:wire),to=lanes*(encode?wire:native);
    if(n%from||cap<(n/from)*to)return false;
    constexpr size_t order[]={0,1,2,4,5,3};
    for(size_t g=0;g<n/from;++g){
        const B *input=src+g*from;B *output=dst+g*to;
        for(size_t slot=0;slot<lanes;++slot){
            size_t lane=bd&&channels==6?order[slot]:slot;
            size_t high=(bd?wire:2)*slot,low=bd?high+2:2*lanes+slot;
            if(encode){
                const B *p=input+lane*native;
                output[high]=p[native-1];output[high+1]=p[native-2];if(bits==24)output[low]=p[1];
            }else{
                B *p=output+lane*native;p[native-1]=input[high];p[native-2]=input[high+1];
                if(bits==24){p[1]=input[low];p[0]=0;}
            }
        }
    }
    *written=(n/from)*to;return true;
}
