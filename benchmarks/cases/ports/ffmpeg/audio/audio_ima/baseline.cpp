// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <cstddef>
#include <cstdint>
// IMA/DVI ADPCM step sizes, Recommended Practices 3.00, section 6.1.
static constexpr int steps[] = {7,8,9,10,11,12,13,14,16,17,19,21,23,25,28,31,34,37,41,45,50,55,60,66,73,80,88,97,107,118,130,143,157,173,190,209,230,253,279,307,337,371,408,449,494,544,598,658,724,796,876,963,1060,1166,1282,1411,1552,1707,1878,2066,2272,2499,2749,3024,3327,3660,4026,4428,4871,5358,5894,6484,7132,7845,8630,9493,10442,11487,12635,13899,15289,16818,18500,20350,22385,24623,27086,29794,32767};
extern "C" bool cpp_audio_ima(const std::uint8_t *src,std::size_t n,std::uint8_t *dst,std::size_t cap,
                              std::uint64_t channels,std::uint64_t channel,std::uint64_t *written) {
    if(channels<1 || channels>2 || channel>=channels || n<4*channels || n%(4*channels)) return false;
    for(std::size_t c=0;c<channels;++c) if(src[4*c+2]>88) return false;
    const auto bytes=2+4*(n-4*channels)/channels;
    if(bytes>cap) return false;
    const auto *header=src+4*channel;
    int x=std::int16_t(header[0]|(unsigned(header[1])<<8)),index=header[2];
    std::size_t out=0;
    auto emit=[&]{dst[out++]=x;dst[out++]=std::uint16_t(x)>>8;};
    emit();
    for(std::size_t at=4*(channels+channel);at<n;at+=4*channels) {
        for(unsigned j=0;j<4;++j) for(unsigned shift:{0u,4u}) {
            const unsigned code=(src[at+j]>>shift)&15;
            const int s=steps[index],d=(s>>3)+((code&1)?s>>2:0)+((code&2)?s>>1:0)+((code&4)?s:0);
            x=std::clamp(x+((code&8)?-d:d),-32768,32767);
            index=std::clamp(index+((code&4)?2*int(code&3)+2:-1),0,88);
            emit();
        }
    }
    *written=bytes;
    return true;
}
