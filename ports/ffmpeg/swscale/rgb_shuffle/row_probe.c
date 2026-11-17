/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Emit whole destination allocations for the registered row ABI. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libswscale/rgb2rgb.h"

#ifdef VIVE_RGB_OBSERVE
#include <vive_swscale_rgb_shuffle.h>

/* Link the same generated objects behind a forwarding symbol. Counting the
 * success edge distinguishes actual Surface execution from a native fallback. */
static unsigned hits[3], refusals;
#define SPANS const uint8_t *src, size_t size, uint8_t *dst, size_t capacity
#define WITNESS(name,slot,signature,actuals)                 \
    bool observed_##name signature;                          \
    bool vive_sws_rgb_##name signature {                     \
        bool ok=observed_##name actuals;                      \
        if (ok) hits[slot]++; else refusals++;                \
        return ok;                                           \
    }
WITNESS(packed,0,(SPANS,uint64_t in,uint64_t out,uint64_t reverse,uint64_t big),
        (src,size,dst,capacity,in,out,reverse,big))
WITNESS(wide,1,(SPANS,uint64_t in,uint64_t out,uint64_t reverse,uint64_t swap,uint64_t big),
        (src,size,dst,capacity,in,out,reverse,swap,big))
WITNESS(shuffle,2,(SPANS,uint64_t order),(src,size,dst,capacity,order))
#endif

typedef void (*Row)(const uint8_t *, uint8_t *, int);

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    if (argv[1][0]=='0') av_force_cpu_flags(0);
    ff_sws_rgb2rgb_init();
    struct { const char *name; Row row; int in, out; } rows[] = {
#define P(name,a,b) {#name,name,(a+7)/8,(b+7)/8}
        P(rgb12to15,12,15), P(rgb12tobgr12,12,12),
        P(rgb15to16,15,16), P(rgb15to24,15,24), P(rgb15to32,15,32),
        P(rgb15tobgr15,15,15), P(rgb15tobgr16,15,16), P(rgb15tobgr24,15,24), P(rgb15tobgr32,15,32),
        P(rgb16to15,16,15), P(rgb16to24,16,24), P(rgb16to32,16,32),
        P(rgb16tobgr15,16,15), P(rgb16tobgr16,16,16), P(rgb16tobgr24,16,24), P(rgb16tobgr32,16,32),
        P(rgb24to15,24,15), P(rgb24to16,24,16), P(rgb24to32,24,32),
        P(rgb24tobgr15,24,15), P(rgb24tobgr16,24,16), P(rgb24tobgr24,24,24), P(rgb24tobgr32,24,32),
        P(rgb32to15,32,15), P(rgb32to16,32,16), P(rgb32to24,32,24),
        P(rgb32tobgr15,32,15), P(rgb32tobgr16,32,16), P(rgb32tobgr24,32,24),
#define S(n) P(shuffle_bytes_##n,32,32)
        S(0321), S(2103), S(1230), S(3012), S(3210), S(3102), S(2013), S(2130), S(1203),
#define W(name,a,b) P(name##_bswap,a,b), P(name##_nobswap,a,b)
        W(rgb48tobgr48,48,48), W(rgb48to64,48,64), W(rgb48tobgr64,48,64),
        W(rgb64to48,64,48), W(rgb64tobgr48,64,48), W(x2rgb10to48,30,48),
        W(x2rgb10to64,30,64), W(x2rgb10tobgr48,30,48), W(x2rgb10tobgr64,30,64)
    };
    static const int widths[]={1,2,3,4,7,8,9,15,16,17,31,32,33,63,64,65,127,257};
    _Alignas(64) uint8_t input[2304],output[2304];
    for (size_t r=0;r<sizeof rows/sizeof rows[0];r++) {
        uint32_t state=1723;
        for (size_t i=0;i<sizeof input;i++) {
            state=state*1664525u+1013904223u;
            input[i]=(uint8_t)(state>>24);
        }
        for (size_t w=0;w<sizeof widths/sizeof widths[0];w++) {
            int n=widths[w],bytes=n*rows[r].out+128;
            memset(output,0xa5,sizeof output);
            rows[r].row(input+64,output+64,n*rows[r].in);
            printf("%s %d %d\n",rows[r].name,n,bytes);
            if (fwrite(output,1,bytes,stdout)!=(size_t)bytes) return 1;
        }
    }
#ifdef VIVE_RGB_OBSERVE
    fprintf(stderr,"checked packed=%u wide=%u shuffle=%u refused=%u\n",hits[0],hits[1],hits[2],refusals);
    if (refusals || hits[0]+hits[1]+hits[2] !=
        (sizeof rows/sizeof rows[0])*(sizeof widths/sizeof widths[0])) return 3;
#endif
    return ferror(stdout)!=0;
}
