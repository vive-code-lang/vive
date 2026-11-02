// SPDX-License-Identifier: LGPL-2.1-or-later
// FFmpeg 8.1.1 Layer III short IMDCT, by Fabrice Bellard and FFmpeg contributors.
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#pragma clang fp contract(off)
using B=std::uint8_t;
static float load(const B *p,int i) { float x; std::memcpy(&x,p+4*i,4); return x; }
static void store(B *p,int i,float x) { std::memcpy(p+4*i,&x,4); }
static std::array<float,12> transform(const B *src,int window) {
    float x[6];
    for (int i=0;i<6;++i) x[i]=load(src,window+i*3);
    for (int i=5;i>0;--i) x[i]+=x[i-1];
    x[5]+=x[3]; x[3]+=x[1];
    x[2]*=0x1.bb67aep-1f; x[3]*=0x1.bb67aep+0f;
    const float a=x[0]-x[4], b=(x[1]-x[5])*0x1.6a09e6p-1f;
    x[0]+=x[4]*0.5f;
    x[4]=x[0]+x[2];
    x[5]+=2*x[1];
    x[1]=(x[5]+x[3])*0x1.0907dcp-2f;
    x[0]-=x[2];
    x[5]=(x[5]-x[3])*0x1.ee8dd4p-1f;
    return {x[0]-x[5],a-b,x[4]-x[1],x[4]-x[1],a-b,x[0]-x[5],
            x[0]+x[5],a+b,x[4]+x[1],x[4]+x[1],a+b,x[0]+x[5]};
}
extern "C" bool cpp_audio_mp3_short(const B *src,std::size_t n,const B *old,std::size_t old_size,
                                    const B *win,std::size_t win_size,B *tmp,std::size_t tmp_size,
                                    B *pcm,std::size_t pcm_size,B *next,std::size_t next_size,std::uint64_t *written) {
    if (n<72 || old_size<276 || win_size<48 || tmp_size<144 || pcm_size<72 || next_size<72) return false;
    std::array<std::array<float,12>,3> bands;
    for (int j=0;j<3;++j) {
        bands[j]=transform(src,j);
        std::memcpy(tmp+48*j,bands[j].data(),48);
    }
    for (int i=0;i<6;++i) {
        const float low=load(win,i), high=load(win,i+6);
        store(pcm,i,load(old,4*i));
        store(pcm,i+6,bands[0][i]*low+load(old,4*(i+6)));
        store(pcm,i+12,bands[1][i]*low+bands[0][i+6]*high);
        store(next,i,bands[2][i]*low+bands[1][i+6]*high);
        store(next,i+6,bands[2][i+6]*high);
        store(next,i+12,0);
    }
    *written=18;
    return true;
}
