// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <cstddef>
#include <cstdint>
using B=std::uint8_t;using W=std::uint64_t;
struct Pitch{int lag,fraction;};
static Pitch narrow(int mode,int sub,int code,int &state){
    const bool absolute=sub==0||(sub==2&&mode>1);Pitch p;
    if(mode==7){
        if(absolute&&code>=463)p={code-368,0};
        else if(absolute){p.lag=(code+107)/6;p.fraction=code+105-6*p.lag;}
        else{const int delta=(code+5)/6-1;p={std::clamp(state-5,18,134)+delta,code-6*delta-3};}
    }else{
        int third;
        if(absolute)third=code<197?code+59:3*code-335;
        else if(mode<=3){
            const int start=std::clamp(state-5,20,134);
            third=code<4?3*(start+code)+1:code<12?3*start+code+7:3*(start+code-6)+1;
        }else{
            const int start=mode==5?std::clamp(state-10,20,124):std::clamp(state-5,20,134);
            third=code-1+3*start;
        }
        p={third/3,2*(third%3-1)};
    }
    state=p.lag;return p;
}
static Pitch broad(int mode,int sub,int code,int &state){
    const bool absolute=sub==0||(sub==2&&mode!=0);
    const bool low=mode<=1;
    int quarter,round;
    if(absolute&&low){quarter=code<116?2*(code+68):4*(code-24);round=2;}
    else if(absolute&&code<376){quarter=code+136;round=1;}
    else if(absolute&&code<440){quarter=2*(code-120);round=2;}
    else if(absolute){quarter=4*(code-280);round=0;}
    else{quarter=4*state+(low?2*code:code);round=low?2:1;}
    if(absolute)state=std::clamp(quarter/4-8,34,216);
    const int lag=(quarter+round)/4;return {lag,quarter-4*lag};
}
extern "C" bool cpp_audio_amr_pitch(const B *src,size_t n,B *dst,size_t cap,W wide,W *final){
    if(wide>1||n%9||cap<n/9*8)return false;
    int state=0;size_t off=0;
    for(size_t at=0;at<n;at+=9){
        const int mode=src[at];if(mode>7+int(wide))return false;
        for(int sub=0;sub<4;++sub){
            const B *b=src+at+1+2*sub;int code=b[0]+256*b[1];
            Pitch p=wide?broad(mode,sub,code,state):narrow(mode,sub,code,state);
            dst[off++]=B(p.lag);dst[off++]=B(p.fraction+2);
        }
    }
    *final=W(state);return true;
}
