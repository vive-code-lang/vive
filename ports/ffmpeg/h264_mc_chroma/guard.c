/* Check the actual six callback signatures against FFmpeg's portable functions. */
#include "libavcodec/h264chroma.h"
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#include "libavutil/cpu.h"
#include "h264_mc_chroma_adapter.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t prng=264;
static unsigned sample(void)
{
    prng ^= prng<<13;
    prng ^= prng>>17;
    prng ^= prng<<5;
    return prng;
}

static void samples(uint8_t *p,size_t len,unsigned depth)
{
    unsigned mask=(1u<<depth)-1, unit=1+(depth>8);
    for(size_t i=0;i<len;i+=unit) {
        unsigned v=sample() & mask;
        p[i]=(uint8_t)v;
        if(unit==2) p[i+1]=(uint8_t)(v>>8);
    }
}

static h264_chroma_mc_func get(const H264ChromaContext *ctx,int width,int avg)
{
    int i=width==8?0:width==4?1:2;
    return avg ? ctx->avg_h264_chroma_pixels_tab[i] : ctx->put_h264_chroma_pixels_tab[i];
}

/* Enumerate each row, including the last source support sample. Exact ASan
 * allocations detect both underreads and overreads at boundary phases. */
static void distinct(const H264ChromaContext *c,const H264ChromaContext *v,
                     int d,int w,int h,int x,int y,int avg,int stride)
{
    int u=1+(d>8), lo=0,hi=0, dlo=0,dhi=0;
    for(int row=0;row<h;++row) {
        int rowstart=row*stride;
        dlo=FFMIN(dlo,rowstart);
        dhi=FFMAX(dhi,rowstart+w*u);
    }
    for(int row=0;row<h+(y!=0);++row) {
        int rowstart=row*stride;
        lo=FFMIN(lo,rowstart);
        hi=FFMAX(hi,rowstart+(w+(x!=0))*u);
    }
    int n=hi-lo,dn=dhi-dlo;
    uint8_t *s=malloc(n), *s0=malloc(n),*target=malloc(dn),*actual=malloc(dn);
    samples(s,n,d);memcpy(s0,s,n);
    samples(target,dn,d);memcpy(actual,target,dn);
    get(c,w,avg)(target-dlo,s0-lo,stride,h,x,y);
    get(v,w,avg)(actual-dlo,s-lo,stride,h,x,y);
    av_assert0(!memcmp(actual,target,dn) && !memcmp(s,s0,n));
    free(actual);free(target);free(s0);free(s);
}

static void overlap(const H264ChromaContext *c,const H264ChromaContext *v,
                    int d,int w,int x,int y,int avg,int stride,int delta)
{
    int u=1+(d>8),h=4;
    int ds=FFMIN(0,(h-1)*stride),de=FFMAX(0,(h-1)*stride)+w*u;
    int ss=delta+FFMIN(0,(h-1+(y!=0))*stride);
    int se=delta+FFMAX(0,(h-1+(y!=0))*stride)+(w+(x!=0))*u;
    int lo=FFMIN(ds,ss),hi=FFMAX(de,se),n=hi-lo;
    uint8_t *target=malloc(n),*actual=malloc(n);
    samples(target,n,d);memcpy(actual,target,n);
    get(c,w,avg)(target-lo,target+delta-lo,stride,h,x,y);
    get(v,w,avg)(actual-lo,actual+delta-lo,stride,h,x,y);
    av_assert0(!memcmp(actual,target,n));
    free(actual);free(target);
}

static int refusal_cases(void)
{
    uint8_t source[224],dest[224],before[224],shared[224],s0[224];
    uint64_t out=UINT64_C(0x1eef);
    samples(source,sizeof(source),8);samples(dest,sizeof(dest),8);
    memcpy(before,dest,sizeof(dest));memcpy(shared,source,sizeof(shared));memcpy(s0,shared,sizeof(shared));
#define NO(SN,DN,SO,DO,S,D,W,H,X,Y,A) do {                                                   \
    av_assert0(!vive_h264_mc_chroma(source,SN,dest,DN,SO,DO,S,D,W,H,X,Y,A,HAVE_BIGENDIAN,&out));               \
    av_assert0(out==UINT64_C(0x1eef) && !memcmp(before,dest,sizeof(dest)));                     \
} while(0)
    NO(3,4,0,0,2,8,2,2,0,0,0);
    NO(4,3,0,0,2,8,2,2,0,0,0);
    NO(4,4,0,0,2,8,2,2,1,0,0);  /* right support ends one byte past input */
    NO(4,4,0,0,2,8,2,2,0,1,1);
    NO(6,4,2,2,(uint64_t)-2,8,2,2,0,1,0); /* bottom source row would precede its view */
    NO(224,224,0,0,4,8,2,UINT64_MAX,7,7,1);
    NO(224,224,0,0,8,10,4,2,8,0,1);
    NO(224,224,0,0,8,10,4,2,0,0,2);
    NO(224,224,0,0,8,7,4,2,0,0,0);
    NO(224,224,0,0,9,10,4,2,0,0,0);
    NO(224,224,0,0,8,8,3,2,0,0,0);
    NO(224,224,225,0,8,8,4,0,0,0,0);
#undef NO
    av_assert0(!vive_h264_mc_chroma(shared,16,shared+1,16,0,0,4,8,4,2,0,0,1,HAVE_BIGENDIAN,&out));
    av_assert0(!vive_h264_mc_chroma_shared(shared,16,11,11,4,8,4,2,7,7,1,HAVE_BIGENDIAN,&out));
    av_assert0(!memcmp(s0,shared,sizeof(shared)) && out==UINT64_C(0x1eef));
    av_assert0(vive_h264_mc_chroma(NULL,0,NULL,0,0,0,0,8,2,0,7,7,1,HAVE_BIGENDIAN,&out) && out==0);
    av_assert0(vive_h264_mc_chroma_shared(NULL,0,0,0,0,8,2,0,7,7,1,HAVE_BIGENDIAN,&out) && out==0);
    /* Bytes need no natural alignment, even for 16-bit samples. */
    uint64_t samples_done=0;
    uint8_t s[7]={0,1,0,3,0,5,0},dst[5]={0};
    av_assert0(vive_h264_mc_chroma(s,7,dst,5,1,1,4,10,2,1,4,0,0,0,&samples_done));
    av_assert0(samples_done==2 && dst[1]==2 && dst[2]==0 && dst[3]==4 && dst[4]==0);
    return 14;
}

/* Each lane sees every input pair; its neighbours have different carry bits. */
static void integer_average(void)
{
    H264ChromaContext checked={0};
    vive_h264_mc_chroma_init(&checked,8);
    for(unsigned a=0;a<256;++a) for(unsigned b=0;b<256;++b) {
        uint8_t src[8],dst[8],expected[8];
        for(unsigned i=0;i<8;++i) {
            src[i]=(uint8_t)(a+29*i);
            dst[i]=(uint8_t)(b^((73*i)&255));
            expected[i]=(src[i]+dst[i]+1)>>1;
        }
        get(&checked,8,1)(dst,src,8,1,0,0);
        av_assert0(!memcmp(dst,expected,sizeof(dst)));
    }
}

/* Run the registered scalar callback on native words, then run the same
 * block on byte-swapped storage. Compare the whole allocation after decode. */
static uint16_t swapped(uint16_t value)
{
    return value << 8 | value >> 8;
}

static int other_byte_order(void)
{
    uint16_t src[512], initial[512], reference[512], encoded_src[512], actual[512];
    H264ChromaContext stock = {0};
    const int base = 512, widths[] = { 2, 4, 8 };
    int count = 0;
    ff_h264chroma_init(&stock, 16);
    for (unsigned i = 0; i < 512; ++i) {
        src[i] = sample();
        initial[i] = sample();
        encoded_src[i] = swapped(src[i]);
    }
    for (unsigned w = 0; w < 3; ++w) {
        int width = widths[w];
        for (int avg = 0; avg < 2; ++avg)
            for (int phase = 0; phase < 64; ++phase)
                for (int sign = -1; sign <= 1; sign += 2)
                    for (int shared = 0; shared <= 1; ++shared) {
                        int stride = sign * 2 * (width + 8);
                        int x = phase % 8, y = phase / 8;
                        uint64_t done;
                        memcpy(reference, initial, sizeof(initial));
                        for (unsigned i = 0; i < 512; ++i)
                            actual[i] = swapped(initial[i]);
                        const uint16_t *source = shared ? reference : src;
                        get(&stock, width, avg)((uint8_t*)reference + base + 2, (const uint8_t*)source + base,
                                                stride, 9, x, y);
                        if (shared) {
                            av_assert0(vive_h264_mc_chroma_shared((uint8_t*)actual, sizeof(actual), base, base + 2,
                                            stride, 16, width, 9, x, y, avg, !HAVE_BIGENDIAN, &done));
                        } else {
                            av_assert0(vive_h264_mc_chroma((const uint8_t*)encoded_src, sizeof(encoded_src),
                                            (uint8_t*)actual, sizeof(actual), base, base + 2, stride, 16, width,
                                            9, x, y, avg, !HAVE_BIGENDIAN, &done));
                        }
                        av_assert0(done == 9 * width);
                        for (unsigned i = 0; i < 512; ++i)
                            av_assert0(swapped(actual[i]) == reference[i]);
                        ++count;
                    }
    }
    return count;
}

int main(void)
{
    const int widths[]={2,4,8},heights[]={1,2,4,8,9,16};
    int direct=0,shared=0;
    av_force_cpu_flags(0);
    for(int d=8;d<=16;++d) {
        int u=1+(d>8);
        H264ChromaContext stock={0},checked={0};
        ff_h264chroma_init(&stock,d);
        vive_h264_mc_chroma_init(&checked,d);
        for(size_t wi=0;wi<3;++wi) {
            int w=widths[wi];
            for(int a=0;a<2;++a)
                for(int y=0;y<8;++y)
                    for(int x=0;x<8;++x)
                        for(int sign=-1;sign<=1;sign+=2) {
                            for(size_t hh=0;hh<sizeof(heights)/sizeof(*heights);++hh)
                                for(int pad=0;pad<3;++pad) {
                                    int pitch=(w+(pad==0?0:pad==1?1:16))*u;
                                    distinct(&stock,&checked,d,w,heights[hh],x,y,a,sign*pitch);
                                    ++direct;
                                }
                            const int pitch=(w+8)*u,deltas[]={-pitch,-u,0,u,pitch,4*u};
                            for(size_t k=0;k<6;++k) {
                                overlap(&stock,&checked,d,w,x,y,a,sign*pitch,deltas[k]);
                                ++shared;
                            }
                        }
        }
    }
    integer_average();
    printf("%d exact disjoint callback cases, %d shared-range cases, %d opposite-endian blocks, 65536 integer averages in eight lanes, %d untouched refusals, two empty views and an unaligned word\n",
           direct,shared,other_byte_order(),refusal_cases());
}
