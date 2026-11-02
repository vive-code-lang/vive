// SPDX-License-Identifier: LGPL-2.1-or-later
// FFmpeg 8.1.1 portable IMDCT36, adapted from Fabrice Bellard's mpegaudiodsp_template.c.
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#pragma clang fp contract(off)
using B=std::uint8_t;
using Plane=std::array<float,18>;
static float read(const B *data,int i) { float x;std::memcpy(&x,data+4*i,4);return x; }
static void write(B *data,int i,float x) {std::memcpy(data+4*i,&x,4);}
static void nine(const Plane &x,Plane &out,int lane) {
    auto in=[&](int i){return x[2*i+lane];};
    auto put=[&](int i,float v){out[2*i+lane]=v;};
    float t2=in(4)+in(8)-in(2), t3=in(0)+in(6)*.5f, t1=in(0)-in(6);
    put(3,t1-t2*.5f);put(8,t1+t2);
    float t0=(in(2)+in(4))*.93969262078590838f;
    t1=(in(4)-in(8))*(-.17364817766693035f);
    t2=(in(2)+in(8))*(-.76604444311897803f);
    put(5,t3-t0-t2);put(1,t3+t0+t1);put(7,t3+t2-t1);
    put(2,(in(5)+in(7)-in(1))*(-.86602540378443865f));
    t2=(in(1)+in(5))*.98480775301220806f;
    t3=(in(5)-in(7))*(-.34202014332566873f);
    t0=in(3)*.86602540378443865f;
    t1=(in(1)+in(7))*(-.64278760968653933f);
    put(0,t2+t3+t0);put(6,t2+t1-t0);put(4,t3-t1-t0);
}
extern "C" bool cpp_audio_mp3_granule(B *prefix,std::size_t n,const B *old,std::size_t old_size,
        const B *windows,std::size_t win_size,B *scratch,std::size_t scratch_size,
        B *pcm,std::size_t pcm_size,B *next,std::size_t next_size,std::uint64_t *active,std::uint64_t *longs) {
    if (n<2304 || old_size<2304 || win_size<1280 || scratch_size<144 || pcm_size<2304 || next_size<2304) return false;
    int limit=32;
    while (limit>2) {
        bool live=false;
        for (int i=0;i<72;++i) live|=prefix[(limit-1)*72+i]!=0;
        if (live) break;
        --limit;
    }
    constexpr float gain[]={.5019099187716737f,.5176380902050415f,.5516889594812459f,.6103872943807280f,
                            .7071067811865475f,.8717233978105490f,1.1831007915762493f,1.9318516525781366f,5.7368566228349276f};
    for (int band=0;band<32;++band) {
        int lane=(band/4)*72+band%4;
        if (band>=limit) {
            for (int i=0;i<18;++i) {write(pcm,32*i+band,read(old,lane+4*i));write(next,lane+4*i,0);}
            continue;
        }
        Plane x,tmp;
        std::memcpy(x.data(),prefix+band*72,72);
        for (int i=17;i>=1;--i) x[i]+=x[i-1];
        for (int i=17;i>=3;i-=2) x[i]+=x[i-2];
        std::memcpy(prefix+band*72,x.data(),72);
        nine(x,tmp,0);nine(x,tmp,1);
        std::memcpy(scratch,tmp.data(),72);
        const B *win=windows+(band%2)*640;
        auto publish=[&](int i,float cur,float tail){
            write(pcm,32*i+band,cur*read(win,i)+read(old,lane+4*i));
            write(next,lane+4*i,tail*read(win,i+20));
        };
        for (int j=0;j<4;++j) {
            const int k=4*j;
            const float a=tmp[k+2]+tmp[k], b=(tmp[k+3]+tmp[k+1])*gain[j];
            publish(9+j,a-b,a+b);publish(8-j,a-b,a+b);
            const float c=tmp[k+2]-tmp[k], d=(tmp[k+3]-tmp[k+1])*gain[8-j];
            publish(17-j,c-d,c+d);publish(j,c-d,c+d);
        }
        const float a=tmp[16], b=tmp[17]*gain[4];
        publish(13,a-b,a+b);publish(4,a-b,a+b);
    }
    *active=*longs=limit;
    return true;
}
