/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavutil/intfloat.h"
#include "libavfilter/af_anlmdndsp.h"
#include "distance.h"

#ifdef VIVE_ANLMDN_DISTANCE_ORACLE
#define ff_anlmdn_init vn_test_init
void ff_anlmdn_init(AudioNLMDNDSPContext *dsp);
#include "distance_adapter.h"
#undef ff_anlmdn_init
#endif
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif
static unsigned observed, errors;
static void compare(const char *which, int cpu, int r, int n, uint32_t a, uint32_t b)
{
    observed++;
    if (a != b && errors++ < 12) fprintf(stderr,"%s cpu%d mode%d index%d: %08x/%08x\n",which,cpu,r,n,a,b);
}
static uint32_t sample(uint32_t *s, int p, int i)
{
    *s = *s * 1664525 + 1013904223;
    if (p == 0) return *s >> 9 | ((*s & 1) << 31) | UINT32_C(0x3f000000);
    if (p == 1) return (i % 5) << 19 | UINT32_C(0x3f000000);
    if (p == 2) return (*s & 0x4001) | ((*s & 1) << 31);
    if (p == 3) return (i & 3) == 0 ? UINT32_C(0x80000000) : 0;
    const uint32_t v[]={0x3fb01937,0x7fc00029,0xffc00024,0x7f800000,0xff800000,0x7f800015,1,0x80000000};
    return v[i % 8];
}
int main(void)
{
    const int modes[]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    const int radii[]={0,1,2,3,4,7,8,11,16,23};
    const int counts[]={1,2,3,4,7,8,12,17};
    int have_sse=0, flags=av_get_cpu_flags();
#if ARCH_X86 && HAVE_X86ASM
    have_sse=!!EXTERNAL_SSE(flags);
#endif
    for(int cpu=0;cpu<=have_sse;cpu++) {
        av_force_cpu_flags(cpu ? flags : 0);
        AudioNLMDNDSPContext dsp;
        ff_anlmdn_init(&dsp);
#ifdef VIVE_ANLMDN_DISTANCE_ORACLE
        AudioNLMDNDSPContext surface;
        vn_test_init(&surface);
#endif
        for(int r=0;r<4;r++) {
            if(fesetround(modes[r]))return 1;
            for(int p=0;p<5;p++) {
                float a[179],b[179];
                uint32_t seed=119;
                for(int i=0;i<179;i++) {
                    a[i]=av_int2float(sample(&seed,p,i));
                    b[i]=av_int2float(sample(&seed,p,i+3));
                }
                for(unsigned k=0;k<sizeof(radii)/sizeof(*radii);k++){
                    int rad=radii[k];
                    uint64_t got; size_t bytes=(2*rad+1)*4;
                    uint32_t orig=av_float2int(dsp.compute_distance_ssd(a+32,b+35,rad));
                    if(!vive_anlmdn_distance_windows((uint8_t*)(a+32-rad),bytes,(uint8_t*)(b+35-rad),bytes,
                                                     2*rad+1,cpu,HAVE_BIGENDIAN,&got))return 2;
                    compare("separate",cpu,r,rad,orig,got);
#ifdef VIVE_ANLMDN_DISTANCE_ORACLE
                    compare("ABI separate",cpu,r,rad,orig,av_float2int(surface.compute_distance_ssd(a+32,b+35,rad)));
#endif
                    orig=av_float2int(dsp.compute_distance_ssd(a+40,a+44,rad));
                    if(!vive_anlmdn_distance((uint8_t*)a,sizeof(a),40,44,rad,cpu,HAVE_BIGENDIAN,&got))return 3;
                    compare("overlap",cpu,r,rad,orig,got);
                    for(unsigned t=0;t<sizeof(counts)/sizeof(*counts);t++){
                        int n=counts[t],i=n+3,j=i-n;
                        float old[19]={1,-.25f,0,.5f},fresh[20];
                        memcpy(fresh+1,old,sizeof(old));
                        dsp.compute_cache(old,a+rad,n,rad,i,j);
                        if(!vive_anlmdn_cache((uint8_t*)a,sizeof(a),(uint8_t*)fresh,sizeof(fresh),1,n,rad,i,j,HAVE_BIGENDIAN))return 4;
#ifdef VIVE_ANLMDN_DISTANCE_ORACLE
                        float adapter[19]={1,-.25f,0,.5f};
                        surface.compute_cache(adapter,a+rad,n,rad,i,j);
                        for(int v=0;v<n;v++)compare("ABI cache",cpu,r,v,av_float2int(old[v]),av_float2int(adapter[v]));
#endif
                        for(int v=0;v<n;v++)compare("cache",cpu,r,v,av_float2int(old[v]),av_float2int(fresh[v+1]));
                    }
                }
            }
        }
    }
    fesetround(FE_TONEAREST);
    av_force_cpu_flags(-1);
    printf("anlmdn: %u observations, %u differences, native SSE %d\n",observed,errors,have_sse);
    return errors!=0;
}
