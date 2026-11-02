// SPDX-License-Identifier: LGPL-2.1-or-later
// FFmpeg 8.1.1 portable DCT32 butterfly factorization.
#include <array>
#include <cstdint>
#include <cstring>
#pragma clang fp contract(off)
using Frame = std::array<float,32>;
static constexpr float gains[] = {0x1.004f0a0000000p-1f,0x1.02cd160000000p-1f,0x1.07e8b60000000p-1f,0x1.0fe4d00000000p-1f,0x1.1b30700000000p-1f,0x1.2a76740000000p-1f,0x1.3eb8dc0000000p-1f,0x1.59807a0000000p-1f,0x1.7d33dc0000000p-1f,0x1.adbf3c0000000p-1f,0x1.f1f4760000000p-1f,0x1.2b606a0000000p+0f,0x1.7bf2360000000p+0f,0x1.07655e0000000p+1f,0x1.b42c840000000p+1f,0x1.46148c0000000p+3f,0x1.013d1a0000000p-1f,0x1.0b84f00000000p-1f,0x1.22467e0000000p-1f,0x1.4b2c3a0000000p-1f,0x1.9389000000000p-1f,0x1.0f88920000000p+0f,0x1.b8f24c0000000p+0f,0x1.4679380000000p+2f,0x1.0503ee0000000p-1f,0x1.33e37a0000000p-1f,0x1.ccc9ae0000000p-1f,0x1.480d9e0000000p+1f,0x1.1517a80000000p-1f,0x1.4e7aea0000000p+0f,0x1.6a09e60000000p-1f};
template<int Width> static void butterfly(Frame &x) {
    for (int start=0; start<32; start+=Width) {
        for (int i=0; i<Width/2; ++i) {
            float &a=x[start+i], &b=x[start+Width-1-i];
            const float difference=a-b;
            a+=b;
            const float coefficient=gains[32-Width+i];
            b=difference*(start/Width%2 ? -coefficient : coefficient);
        }
    }
}
extern "C" bool cpp_audio_mp3_dct(const std::uint8_t *band, std::size_t n,
                                  std::uint8_t *out, std::size_t capacity, std::uint64_t *written) {
    if (n<128 || capacity<128) return false;
    Frame x;
    std::memcpy(x.data(),band,128);
    butterfly<32>(x); butterfly<16>(x); butterfly<8>(x); butterfly<4>(x); butterfly<2>(x);
    for (int i=0;i<32;i+=4) {
        x[i+2]+=x[i+3];
        if (i%8) { x[i]+=x[i+2]; x[i+2]+=x[i+1]; x[i+1]+=x[i+3]; }
    }
    constexpr int chain[]={0,4,2,6,1,5,3,7};
    for (int first : {8,24})
        for (int i=0;i<7;++i) x[first+chain[i]]+=x[first+chain[i+1]];
    constexpr int permutation[]={0,16,8,24,4,20,12,28,2,18,10,26,6,22,14,30};
    constexpr int addend[]={24,25,26,27,28,29,30,31,20,21,22,23,18,19,17};
    Frame y;
    for (int i=0;i<16;++i) {
        y[permutation[i]]=x[i];
        y[permutation[i]+1]=i==15 ? x[31] : x[16+i]+x[addend[i]];
    }
    std::memcpy(out,y.data(),128);
    *written=32;
    return true;
}
