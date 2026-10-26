/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_mp3_imdct36_fixed(uint8_t*,size_t,uint8_t*,size_t,uint8_t*,size_t,const uint8_t*,size_t,
                            uint8_t*,size_t,uint64_t,uint64_t*);
bool vive_mp3_imdct12_fixed(const uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t*);
bool vive_mp3_imdct_fixed(uint8_t*,size_t,uint8_t*,size_t,uint8_t*,size_t,const uint8_t*,size_t,
                          uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t*);
void ref_windows(int32_t table[8][40]);
void ref_long(uint32_t*,int32_t*,int32_t*,int32_t*);

void ref_short(uint32_t*,int32_t*);
void ref_granule(int32_t*,int32_t*,int32_t*,int,int);

static uint32_t signal(unsigned i, unsigned salt, unsigned profile) {
    static const uint32_t rails[]={0,1,UINT32_MAX,0x80000000,0x7fffffff,0x80000001,0x7ffffffe,0x40000000};
    uint32_t x=i+12345u*salt+1;
    x=(x^(x>>16))*UINT32_C(0x85ebca6b);
    x=(x^(x>>13))*UINT32_C(0xc2b2ae35);
    return profile==0 ? x^(x>>16) : profile==1 ? rails[(i+salt)%8] :
           profile==2 ? (i&1 ? 0x80000000+i%3 : 0x7fffffff-i%3) : 0;
}

static void pack(uint8_t *dst,const int32_t *src,size_t words,unsigned big) {
    for(size_t i=0;i<words;++i)
        for(unsigned j=0;j<4;++j) dst[4*i+j]=(uint32_t)src[i]>>(8*(big ? 3-j : j));
}

static void matches(const char *label,const uint8_t *actual,const int32_t *src,size_t words,unsigned big) {
    uint8_t expect[576*4];
    assert(words<=576);
    pack(expect,src,words,big);
    if(memcmp(actual,expect,words*4)) {
        for(size_t i=0;i<words;++i) if(memcmp(actual+4*i,expect+4*i,4)) {
            fprintf(stderr,"%s differs at word %zu (big=%u)\n",label,i,big); break;
        }
        assert(false);
    }
}

static unsigned long_cases(int32_t windows[8][40]) {
    unsigned count=0;
    for(unsigned row=0;row<9;++row) for(unsigned profile=0;profile<4;++profile)
        for(unsigned seed=0;seed<16;++seed) {
            int32_t h[18], b[72], o[576], w[40], expected_h[18], expected_b[72], expected_o[576];
            for(unsigned i=0;i<18;++i) h[i]=signal(i,seed,profile);
            for(unsigned i=0;i<72;++i) b[i]=signal(i,seed+3,profile%3);
            for(unsigned i=0;i<576;++i) o[i]=signal(i,seed+12,0);
            for(unsigned i=0;i<40;++i) w[i]=row==8 ? (int32_t)signal(i,seed+15,profile%3) : windows[row][i];
            memcpy(expected_h,h,sizeof h); memcpy(expected_b,b,sizeof b); memcpy(expected_o,o,sizeof o);
            ref_long((uint32_t*)expected_h,expected_b,expected_o,w);
            for(unsigned big=0;big<2;++big) {
                uint8_t hybrid[72+2],buf[288+2],out[2304+2],win[160+2],tmp[72+2];
                memset(hybrid,0xa5,sizeof hybrid); memset(buf,0xa5,sizeof buf); memset(out,0xa5,sizeof out);
                memset(win,0xa5,sizeof win); memset(tmp,0xa5,sizeof tmp);
                pack(hybrid+1,h,18,big); pack(buf+1,b,72,big); pack(out+1,o,576,big); pack(win+1,w,40,big);
                uint64_t samples=UINT64_MAX;
                assert(vive_mp3_imdct36_fixed(hybrid+1,72,buf+1,276,out+1,2180,win+1,160,tmp+1,72,big,&samples));
                assert(samples==18);
                matches("hybrid",hybrid+1,expected_h,18,big); matches("overlap",buf+1,expected_b,72,big);
                matches("out",out+1,expected_o,576,big); matches("window",win+1,w,40,big);
                assert(hybrid[0]==0xa5 && hybrid[73]==0xa5 && buf[0]==0xa5 && buf[289]==0xa5 &&
                       out[0]==0xa5 && out[2305]==0xa5 && win[0]==0xa5 && win[161]==0xa5 &&
                       tmp[0]==0xa5 && tmp[73]==0xa5);
                ++count;
            }
        }
    return count;
}

static unsigned short_cases(void) {
    unsigned count=0;
    for(unsigned profile=0;profile<4;++profile) for(unsigned seed=0;seed<64;++seed) {
        int32_t h[18];
        for(unsigned i=0;i<18;++i) h[i]=signal(i,seed,profile);
        for(unsigned lane=0;lane<3;++lane) {
            int32_t expected[12];
            ref_short((uint32_t*)h+lane,expected);
            for(unsigned big=0;big<2;++big) {
                uint8_t hybrid[72],out[50];
                pack(hybrid,h,18,big); memset(out,0xa5,sizeof out);
                uint64_t samples=UINT64_MAX;
                assert(vive_mp3_imdct12_fixed(hybrid+lane*4,64,out+1,48,big,&samples));
                assert(samples==12 && out[0]==0xa5 && out[49]==0xa5);
                matches("short",out+1,expected,12,big); matches("short input",hybrid,h,18,big);
                ++count;
            }
        }
    }
    return count;
}

static void granule(unsigned block,unsigned mixed,int last,unsigned line,unsigned profile,unsigned big,
                    const uint8_t *windows) {
    int32_t h[576],b[576],o[576];
    uint8_t hybrid[2306],buf[2306],out[2306],tmp[74];
    unsigned seed=1+(unsigned)(last+1)*17+block*3+mixed;
    memset(hybrid,0xa5,sizeof hybrid); memset(buf,0xa5,sizeof buf);
    memset(out,0xa5,sizeof out); memset(tmp,0xa5,sizeof tmp);
    for(unsigned i=0;i<576;++i) b[i]=signal(i,seed+45,profile);
    pack(buf+1,b,576,big);
    for(unsigned pass=0;pass<2;++pass) {
        int stop=last<0 || pass ? -1 : 18*last+(int)line;
        for(int i=0;i<576;++i) {
            h[i]=i<=stop ? (int32_t)signal(i,seed,profile) : 0;
            o[i]=signal(i,seed+7+pass,0);
        }
        if(stop>=0 && !h[stop]) h[stop]=INT32_MIN;
        pack(hybrid+1,h,576,big); pack(out+1,o,576,big);
        ref_granule(h,b,o,block,mixed);
        uint64_t active=UINT64_MAX;
        assert(vive_mp3_imdct_fixed(hybrid+1,2304,buf+1,2304,out+1,2304,windows,1280,tmp+1,72,
                                    block,mixed,big,&active));
        assert(active==(uint64_t)(pass || last<2 ? 2 : last+1));
        matches("granule hybrid",hybrid+1,h,576,big); matches("granule overlap",buf+1,b,576,big);
        matches("granule output",out+1,o,576,big);
        assert(hybrid[0]==0xa5 && hybrid[2305]==0xa5 && buf[0]==0xa5 && buf[2305]==0xa5 &&
               out[0]==0xa5 && out[2305]==0xa5 && tmp[0]==0xa5 && tmp[73]==0xa5);
    }
}

static unsigned granule_cases(int32_t windows[8][40]) {
    unsigned count=0, lines[]={0,8,17};
    for(unsigned big=0;big<2;++big) {
        uint8_t win[1280];
        for(unsigned row=0;row<8;++row) pack(win+160*row,windows[row],40,big);
        for(unsigned block=0;block<4;++block) for(unsigned mixed=0;mixed<2;++mixed)
            for(int last=-1;last<32;++last) for(unsigned line=0;line<(last<0 ? 1u : 3u);++line)
                for(unsigned profile=0;profile<3;++profile) {
                    granule(block,mixed,last,lines[line],profile,big,win);
                    count+=2;
                }
        for(unsigned row=0;row<8;++row) matches("window table",win+row*160,windows[row],40,big);
    }
    return count;
}

static unsigned refusals(void) {
    struct Buffers { uint8_t h[2304],b[2304],o[2304],w[1280],t[72]; } actual, saved;
    memset(&actual,0xa5,sizeof actual); saved=actual;
    uint64_t out=0x25ecd7;
    unsigned count=0;
#define REFUSE(call) do { assert(!(call) && out==0x25ecd7 && !memcmp(&actual,&saved,sizeof actual)); ++count; } while(0)
    for(unsigned field=0;field<5;++field) {
        size_t n[]={72,276,2180,160,72};
        --n[field];
        REFUSE(vive_mp3_imdct36_fixed(actual.h,n[0],actual.b,n[1],actual.o,n[2],actual.w,n[3],actual.t,n[4],0,&out));
        size_t full[]={2304,2304,2304,1280,72};
        --full[field];
        REFUSE(vive_mp3_imdct_fixed(actual.h,full[0],actual.b,full[1],actual.o,full[2],actual.w,full[3],
                                    actual.t,full[4],2,1,0,&out));
    }
    REFUSE(vive_mp3_imdct36_fixed(actual.h,72,actual.b,276,actual.o,2180,actual.w,160,actual.t,72,2,&out));
    REFUSE(vive_mp3_imdct36_fixed(actual.h,72,actual.b,276,actual.o,2180,actual.w,160,actual.h,72,0,&out));
    REFUSE(vive_mp3_imdct_fixed(actual.h,2304,actual.b,2304,actual.o,2304,actual.w,1280,actual.t,72,4,0,0,&out));
    REFUSE(vive_mp3_imdct_fixed(actual.h,2304,actual.b,2304,actual.o,2304,actual.w,1280,actual.t,72,2,2,0,&out));
    REFUSE(vive_mp3_imdct_fixed(actual.h,2304,actual.b,2304,actual.o,2304,actual.w,1280,actual.t,72,2,0,2,&out));
    REFUSE(vive_mp3_imdct_fixed(actual.h,2304,actual.b,2304,actual.o,2304,actual.b,1280,actual.t,72,2,1,0,&out));
    REFUSE(vive_mp3_imdct12_fixed(actual.h,63,actual.o,48,0,&out));
    REFUSE(vive_mp3_imdct12_fixed(actual.h,64,actual.o,47,0,&out));
    REFUSE(vive_mp3_imdct12_fixed(actual.h,64,actual.o,48,2,&out));
    REFUSE(vive_mp3_imdct12_fixed(actual.h,64,actual.h+4,48,0,&out));
    return count;
}

int main(void) {
    int32_t windows[8][40];
    ref_windows(windows);
    printf("{\"long_subbands\":%u,\"short_windows\":%u,\"granules\":%u,\"atomic_refusals\":%u}\n",
           long_cases(windows),short_cases(),granule_cases(windows),refusals());
    return 0;
}
