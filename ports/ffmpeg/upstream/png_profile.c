/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
// Isolate the ordinary RGBA8 upstream PNG filter callback and checked row ABI.
// Input files are the single original IDAT stream and the raw oracle frame.
#define _POSIX_C_SOURCE 200809L
#include "config.h"
#include "libavcodec/png.h"
#include "libavcodec/zlib_wrapper.h"
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "png_vive.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { WIDTH=512, HEIGHT=384, BPP=4, ROW=WIDTH*BPP, PAD=64, STRIDE=ROW+PAD };
static const char *labels[]={"none","sub","up","average","paeth"};
typedef struct {
    const uint8_t *src, *top;
    uint8_t *dst;
    unsigned y, filter;
} Row;
typedef struct {
    uint8_t *encoded, *dest, *zero, *idat, *oracle, *crow;
    size_t n_idat;
    Row by_filter[5][HEIGHT]; int count[5];
    PNGDSPContext dsp;
    FFZStream inflater;
} Profile;

static void insist(int success, const char *why) {
    if (!success) { fprintf(stderr, "Error: %s\n", why); exit(2); }
}
static uint64_t now(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec*1000000000+ts.tv_nsec;
}
static uint8_t *file_bytes(const char *path, size_t *size) {
    FILE *f=fopen(path,"rb"); insist(f!=NULL,path);
    insist(!fseek(f,0,SEEK_END),path); *size=(size_t)ftell(f);
    rewind(f); uint8_t *bytes=av_mallocz(*size+PAD); insist(bytes!=NULL,"malloc");
    insist(fread(bytes,1,*size,f)==*size,path); fclose(f); return bytes;
}
static void dispatch(Profile *p) {
    int flags=av_get_cpu_flags(); PNGDSPContext generic;
    av_force_cpu_flags(0); ff_pngdsp_init(&generic);
    av_force_cpu_flags(-1); ff_pngdsp_init(&p->dsp);
    printf("dispatch flags=0x%x add_bytes_l2=%p paeth=%p generic_up=%d generic_paeth=%d",
           flags,(void*)p->dsp.add_bytes_l2,(void*)p->dsp.add_paeth_prediction,
           p->dsp.add_bytes_l2==generic.add_bytes_l2,p->dsp.add_paeth_prediction==generic.add_paeth_prediction);
#if ARCH_AARCH64 && HAVE_NEON_EXTERNAL
    extern void ff_png_add_bytes_l2_neon(uint8_t *,const uint8_t *,const uint8_t *,int);
    extern void ff_png_add_paeth_prediction_neon(uint8_t *,const uint8_t *,const uint8_t *,int,int);
    printf(" ff_png_add_bytes_l2_neon=%p match=%d ff_png_add_paeth_prediction_neon=%p match=%d",
           (void*)ff_png_add_bytes_l2_neon,p->dsp.add_bytes_l2==ff_png_add_bytes_l2_neon,
           (void*)ff_png_add_paeth_prediction_neon,p->dsp.add_paeth_prediction==ff_png_add_paeth_prediction_neon);
#endif
#if ARCH_X86 && HAVE_SSE2_EXTERNAL
    extern void ff_add_bytes_l2_sse2(uint8_t *,const uint8_t *,const uint8_t *,int);
    printf(" ff_add_bytes_l2_sse2=%p match=%d",(void*)ff_add_bytes_l2_sse2,p->dsp.add_bytes_l2==ff_add_bytes_l2_sse2);
#endif
#if ARCH_X86 && HAVE_SSSE3_EXTERNAL
    extern void ff_png_add_paeth_prediction_ssse3(uint8_t *,const uint8_t *,const uint8_t *,int,int);
    printf(" ff_png_add_paeth_prediction_ssse3=%p match=%d",(void*)ff_png_add_paeth_prediction_ssse3,
           p->dsp.add_paeth_prediction==ff_png_add_paeth_prediction_ssse3);
#endif
    printf(" zlib=%s\n",zlibVersion());
}
// Capture once before timing. The timed mode writes each output row into the
// same aligned crow_buf, as png_decode_idat does before calling its row filter.
static void inflate_rows(Profile *p, int capture) {
    z_stream *s=&p->inflater.zstream; int y=0, ret=0;
    s->next_in=p->idat; s->avail_in=(uInt)p->n_idat;
    s->next_out=p->crow; s->avail_out=ROW+1;
    while (s->avail_in) {
        ret=inflate(s,Z_PARTIAL_FLUSH);
        insist(ret==Z_OK || ret==Z_STREAM_END,"inflate");
        if (!s->avail_out) {
            if (capture) {
                insist(y<HEIGHT,"extra decoded rows");
                unsigned filter=p->crow[0]; insist(filter<5,"invalid filter");
                uint8_t *src=p->encoded+(size_t)y*STRIDE+16;
                memcpy(src,p->crow+1,ROW);
                Row row={src, y ? p->dest+(size_t)(y-1)*STRIDE : p->zero,
                         p->dest+(size_t)y*STRIDE,(unsigned)y,filter};
                p->by_filter[filter][p->count[filter]++]=row;
            }
            y++; s->next_out=p->crow; s->avail_out=ROW+1;
        }
    }
    insist(ret==Z_STREAM_END && y==HEIGHT && s->total_out==HEIGHT*(ROW+1),"inflate shape");
}
static inline void stock(Profile *p, const Row *r) {
    ff_png_filter_row(&p->dsp,r->dst,r->filter,r->src,r->top,ROW,BPP);
}
static inline void vive(const Row *r) {
    uint64_t written;
    if (!vive_png_unfilter(r->src,ROW,r->top,r->y ? ROW : 0,r->dst,ROW,r->filter,BPP,&written) ||
        written!=ROW) { fprintf(stderr,"Vive refused row %u\n",r->y); exit(2); }
}
static void preflight(Profile *p, const char *stream, const char *raw) {
    size_t nraw; p->idat=file_bytes(stream,&p->n_idat); p->oracle=file_bytes(raw,&nraw);
    insist(nraw==(size_t)HEIGHT*ROW,"raw frame length");
    p->encoded=av_mallocz((size_t)HEIGHT*STRIDE+PAD);
    p->dest=av_mallocz((size_t)HEIGHT*STRIDE+PAD); p->zero=av_mallocz(ROW+PAD);
    p->crow=av_mallocz(ROW+16+PAD)+15;
    insist(ff_inflate_init(&p->inflater,NULL)==0,"inflate init");
    inflate_rows(p,1);
    // Sequential reconstruction with each implementation's own prior output.
    for (int impl=0;impl<2;impl++) {
        memset(p->dest,0xA5,(size_t)HEIGHT*STRIDE);
        int idx[5]={0};
        for (int y=0;y<HEIGHT;y++) {
            unsigned f=(unsigned)y%5; Row *r=&p->by_filter[f][idx[f]++];
            insist(r->y==(unsigned)y,"expected rotating filter order");
            if (impl) vive(r); else stock(p,r);
            if (memcmp(r->dst,p->oracle+(size_t)y*ROW,ROW)) {
                fprintf(stderr,"row mismatch impl=%s row=%d filter=%u\n",impl?"vive":"stock",y,f); exit(2);
            }
        }
    }
    printf("preflight stock_bytes=%d vive_bytes=%d filtered_bytes=%d rows=%d,%d,%d,%d,%d idat_bytes=%zu "
           "input_mod16=%zu output_mod16=%zu pad=%d\n",HEIGHT*ROW,HEIGHT*ROW,HEIGHT*(ROW+1),
           p->count[0],p->count[1],p->count[2],p->count[3],p->count[4],p->n_idat,
           (size_t)p->by_filter[0][0].src%16,(size_t)p->dest%16,PAD);
}
// Each repeat visits every genuine row of the selected class. Groups retain
// their preflight previous-row bytes. The same output locations are reused.
static uint64_t run_rows(Profile *p,int impl,int filter,int repeats) {
    int n=p->count[filter]; Row *rows=p->by_filter[filter];
    uint64_t start=now();
    if (impl) {
        for (int rep=0;rep<repeats;rep++) for (int i=0;i<n;i++) vive(&rows[i]);
    } else {
        for (int rep=0;rep<repeats;rep++) for (int i=0;i<n;i++) stock(p,&rows[i]);
    }
    return now()-start;
}
static uint64_t run_inflate(Profile *p,int repeats) {
    uint64_t elapsed=0;
    for (int rep=0;rep<repeats;rep++) {
        insist(inflateReset(&p->inflater.zstream)==Z_OK,"inflate reset");
        uint64_t start=now(); inflate_rows(p,0); elapsed+=now()-start;
    }
    return elapsed;
}
static unsigned next_random(unsigned *seed) {
    *seed ^= *seed<<13; *seed ^= *seed>>17; *seed ^= *seed<<5; return *seed;
}
int main(int argc,char **argv) {
    insist(argc==4 || argc==7,"idat rgba preflight [blocks row_repeats inflate_repeats]");
    Profile p={0}; dispatch(&p); preflight(&p,argv[1],argv[2]);
    if (!strcmp(argv[3],"bench") && argc==7) {
        int blocks=atoi(argv[4]), reps=atoi(argv[5]), inflates=atoi(argv[6]);
        insist(blocks>0 && reps>0 && inflates>0,"positive repetitions");
        for (int f=0;f<5;f++) { run_rows(&p,0,f,2); run_rows(&p,1,f,2); }
        run_inflate(&p,2);
        unsigned seed=8911; int filters[6]={0,1,2,3,4,5};
        for (int block=0;block<blocks;block++) {
            for (int pos=5;pos>0;pos--) { int other=next_random(&seed)%(pos+1);
                int tmp=filters[pos]; filters[pos]=filters[other]; filters[other]=tmp; }
            for (int i=0;i<6;i++) {
                int f=filters[i];
                if (f==5) {
                    printf("sample\t%d\t0\tzlib\tinflate\t%d\t%"PRIu64"\n",
                           block, inflates,run_inflate(&p,inflates)); continue;
                }
                // Alternate which implementation runs first for each filter.
                for (int pos=0;pos<2;pos++) {
                    int impl=(block+f+pos)%2;
                    uint64_t ns=run_rows(&p,impl,f,reps);
                    printf("sample\t%d\t%d\t%s\t%s\t%d\t%"PRIu64"\n",block,pos,
                           impl?"vive":"stock",labels[f],reps*p.count[f],ns);
                }
            }
            fflush(stdout);
        }
    } else insist(!strcmp(argv[3],"preflight") && argc==4,"use bench or preflight");
    ff_inflate_end(&p.inflater); av_free(p.idat); av_free(p.oracle); av_free(p.encoded);
    av_free(p.dest); av_free(p.zero); av_free(p.crow-15);
    return 0;
}
