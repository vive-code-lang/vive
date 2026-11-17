/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/mpegaudiodsp.h"
#include "libavutil/cpu.h"
#include "../float/fenv/controls.h"

typedef struct Vectors { _Alignas(32) uint32_t in[584], history[584], out[584]; } Vectors;
static uint32_t word(unsigned *state)
{
    *state=*state*1664525u+1013904223u;
    return *state;
}
static uint32_t pattern(unsigned *s, int kind)
{
    static const uint32_t exceptions[]={0,0x80000000,1,0x80000001,0x7f800000,0xff800000,
                                        0x7fc14881,0xffc24182,0x7f980243,0xff880674,0x007fffff,0x00800000};
    uint32_t r=word(s);
    if(kind==2)return exceptions[(r>>8)%(sizeof(exceptions)/sizeof(*exceptions))];
    if(kind==1)return (r&0x807fffff) | ((113+(r>>26))<<23);
    return r;
}
static void emit(const Vectors *v,int flags)
{
    assert(fwrite(&flags,1,sizeof(flags),stdout)==sizeof(flags));
    assert(fwrite(v,1,sizeof(*v),stdout)==sizeof(*v));
}

int main(int argc,char **argv)
{
    assert(argc==2);
    int cpu=atoi(argv[1]);av_force_cpu_flags(cpu);
    MPADSPContext d;ff_mpadsp_init(&d);
    unsigned seed=47;
    for(int floating=0;floating!=2;++floating)for(int count=-1;count<=32;++count) {
        for(int block=0;block<4;++block)for(int mixed=0;mixed<2;++mixed) {
            Vectors v;
            for(int i=0;i<584;++i){
                v.in[i]=pattern(&seed,floating);v.history[i]=pattern(&seed,floating);v.out[i]=word(&seed);
            }
            mpa_test_controls(0,0);
            if(floating)d.imdct36_blocks_float((float *)v.out,(float *)v.history,(float *)v.in,count,mixed,block);
            else d.imdct36_blocks_fixed((int *)v.out,(int *)v.history,(int *)v.in,count,mixed,block);
            emit(&v,mpa_test_status());
        }
    }
    static const int counts[]={1,3,4,5,7,8,14,31,32};
    #if defined(__aarch64__)
    enum { denormal_modes = 16 };
#else
    enum { denormal_modes = 4 };
#endif
    for(int mode=0;mode<4;++mode)for(int fz=0;fz<denormal_modes;++fz) {
        for(unsigned k=0;k<sizeof(counts)/sizeof(*counts);++k)for(int special=1;special<=2;++special) {
            Vectors v;
            for(int i=0;i<584;++i){
                v.in[i]=pattern(&seed,special);v.history[i]=pattern(&seed,special);v.out[i]=word(&seed);
            }
            mpa_test_controls(mode,fz);
            d.imdct36_blocks_float((float *)v.out,(float *)v.history,(float *)v.in,counts[k],k&1,k%4);
            emit(&v,mpa_test_status());
        }
    }
    return 0;
}
