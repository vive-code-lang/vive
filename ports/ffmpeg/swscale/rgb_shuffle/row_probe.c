/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Emit whole destination allocations for the registered row ABI. */
#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libswscale/rgb2rgb.h"
#include "../test_guard.h"
#ifdef VIVE_RGB_BACKED
#include <swscale_rgb_alias.h>
#endif
#if ARCH_RISCV && HAVE_RV && __riscv_xlen == 64
void ff_shuffle_bytes_3210_rvb(const uint8_t *, uint8_t *, int);
#endif

#ifdef VIVE_RGB_OBSERVE
#include <vive_swscale_rgb_shuffle.h>

/* Link the same generated objects behind a forwarding symbol. Counting the
 * success edge distinguishes actual Surface execution from a native fallback. */
static unsigned hits[4], refusals;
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
WITNESS(ordered,3,(const uint8_t *p,size_t n,const uint8_t *s,size_t m,uint8_t *dst,size_t cap,
                   uint64_t mid,uint64_t shared,uint64_t bytes,uint64_t in,uint64_t out,uint64_t rev,
                   uint64_t swap,uint64_t big,uint64_t perm,uint64_t backend,uint64_t profile,uint64_t lanes),
        (p,n,s,m,dst,cap,mid,shared,bytes,in,out,rev,swap,big,perm,backend,profile,lanes))
#endif

typedef void (*Row)(const uint8_t *, uint8_t *, int);

int main(int argc, char **argv)
{
    if (argc != 2 && argc != 3) return 2;
    if (argv[1][0]=='0') av_force_cpu_flags(0);
    ff_sws_rgb2rgb_init();
    struct { const char *name; Row row; int in, out, input, output, installed; } rows[] = {
#define P(name,a,b) {#name,name,(a+7)/8,(b+7)/8,a,b,_Generic(&(name), Row*:1, default:0)}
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
    if (argc == 3 && !strcmp(argv[2],"bounded")) {
        static const int lengths[]={0,1,2,3,4,5,6,7,9,15,16,17,23,31,33,63,65};
#ifdef VIVE_RGB_BACKED
        uint8_t *input_end=sws_test_guarded_end(256)+256, *output_end=sws_test_guarded_end(256)+256;
#endif
        for (unsigned r=0; r<sizeof(rows)/sizeof(rows[0]); ++r)
        for (unsigned i=0; i<sizeof(lengths)/sizeof(lengths[0]); ++i) {
            int bytes=lengths[i], complete=bytes/rows[r].in, length=complete*rows[r].out;
#ifdef VIVE_RGB_BACKED
            uint8_t *src=input_end-bytes, *dst=output_end-length;
#else
            uint8_t *src=input, *dst=output;
#endif
            for (int j=0;j<bytes;++j) src[j]=(uint8_t)(j*73+17*r+bytes);
            memset(dst,0xa3,length);
#ifdef VIVE_RGB_BACKED
            rows[r].row(src,dst,bytes);
#else
            if (complete) rows[r].row(src,dst,complete*rows[r].in);
#endif
            printf("%s %dB %d\n",rows[r].name,bytes,length);
            if (fwrite(dst,1,length,stdout)!=(size_t)length) return 1;
        }
        return ferror(stdout)!=0;
    }
    if (argc == 3) {
        int partial = !strcmp(argv[2],"partial");
        if (!partial && strcmp(argv[2],"alias")) return 2;
        static const int offsets[]={-65,-33,-17,-8,-3,-1,0,1,3,8,17,33,65};
        static const int alignments[]={0,3,15};
        _Alignas(64) uint8_t backing[sizeof(input)+512];
        unsigned requested=0;
        for (unsigned r=0; r<sizeof(rows)/sizeof(rows[0]); ++r)
        for (unsigned w=0; w<sizeof(widths)/sizeof(widths[0]); ++w)
        for (unsigned d=0; d<sizeof(offsets)/sizeof(offsets[0]); ++d)
        for (unsigned a=0; a<sizeof(alignments)/sizeof(alignments[0]); ++a) {
            int n=widths[w], src=160+alignments[a], dst=src+offsets[d];
            int before=n*rows[r].in, after=n*rows[r].out;
            if (src+before<=dst || dst+after<=src) continue;
            int size=(src+before>dst+after?src+before:dst+after)+64;
            for (int i=0; i<size; ++i) backing[i]=(uint8_t)(i*73+(i>>2)*11+17*r+w);
            int bytes = before - partial;
#ifdef VIVE_RGB_BACKED
            if (partial) {
                int order=256, reverse=strstr(rows[r].name,"tobgr")!=NULL, swap=strstr(rows[r].name,"_bswap")!=NULL;
                if (!strncmp(rows[r].name,"shuffle_bytes_",14)) {
                    order=0;
                    for (int i=0;i<4;++i) order|=(rows[r].name[14+i]-'0')<<(i*2);
                }
                ViveRgbBinding mode = rows[r].installed ?
                    vive_rgb_binding(rows[r].input,rows[r].output,reverse,order,av_get_cpu_flags()) : (ViveRgbBinding){0};
                uint64_t reads,writes;
                if (!vive_sws_rgb_footprint(bytes,rows[r].input,rows[r].output,reverse,HAVE_BIGENDIAN,order,
                                            mode.backend,mode.profile,mode.lanes,&reads,&writes)) return 2;
                if (reads>(size_t)(size-src) || writes>(size_t)(size-dst)) return 2;
                FFViveOverlapView v=ff_vive_overlap_view(backing+src,reads,backing+dst,writes);
                if (!vive_sws_rgb_ordered(v.prefix,v.before,v.suffix,v.after,backing+dst,writes,v.middle,v.shared,
                                          bytes,rows[r].input,rows[r].output,reverse,swap,HAVE_BIGENDIAN,order,
                                          mode.backend,mode.profile,mode.lanes)) return 2;
            } else
#endif
#if !defined(VIVE_RGB_BACKED) && ARCH_RISCV && HAVE_RV && __riscv_xlen == 64
            if (partial && rows[r].row == ff_shuffle_bytes_3210_rvb) {
                /* The original RVB loop increments by four until its end.
                 * A non-word end can never be reached. Keep its single-word
                 * prologue and double-word groups on the actual shared bytes. */
                int first = ((bytes & 1) && bytes >= 4) ? 4 : 0;
                if (first) rows[r].row(backing+src,backing+dst,first);
                rows[r].row(backing+src+first,backing+dst+first,(bytes-first)&~3);
            } else
#endif
                rows[r].row(backing+src,backing+dst,bytes);
            printf("%s %dB@%d%+d %d\n",rows[r].name,bytes,alignments[a],offsets[d],size);
            if (fwrite(backing,1,size,stdout)!=(size_t)size) return 1;
            ++requested;
        }
#ifdef VIVE_RGB_OBSERVE
        fprintf(stderr,"checked ordered=%u refused=%u\n",hits[3],refusals);
        if (refusals || hits[3]!=requested) return 3;
#endif
        return ferror(stdout)!=0;
    }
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
    if (refusals || hits[0]+hits[1]+hits[2]+hits[3] !=
        (sizeof rows/sizeof rows[0])*(sizeof widths/sizeof widths[0])) return 3;
#endif
    return ferror(stdout)!=0;
}
