/* Test and timing bridge. Pixel conversion in the Vive arm is exclusively the checked export. */
#define _POSIX_C_SOURCE 200809L
#include "planar_inverse.h"
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavutil/log.h"
#include "libavutil/pixfmt.h"
#include "libswscale/swscale.h"

static const int src_formats[]={AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV422P,AV_PIX_FMT_YUV444P};
static const int rgb_formats[]={AV_PIX_FMT_RGB24,AV_PIX_FMT_BGR24,AV_PIX_FMT_RGB0,
                                AV_PIX_FMT_BGR0,AV_PIX_FMT_RGBA,AV_PIX_FMT_BGRA};
enum { REUSED, FRESH, CHECKED, CHECKED_BACKING };

struct PlanarTrial {
    int w,h,sub,layout,range,matrix,location,arithmetic,inverse;
    int width[4],height[4];
    uint8_t fill;
    AVFrame *input,*out[3];
    SwsContext *ctx;
    uint64_t published[3];
};

static AVFrame *allocate_frame(const struct PlanarTrial *t,bool rgb,int signs,unsigned pattern) {
    AVFrame *f=av_frame_alloc();
    if (!f) return NULL;
    f->format=rgb?rgb_formats[t->layout]:src_formats[t->sub];
    f->width=t->w; f->height=t->h;
    f->color_range=rgb?AVCOL_RANGE_JPEG:t->range;
    f->colorspace=rgb?AVCOL_SPC_RGB:t->matrix;
    f->chroma_location=rgb?AVCHROMA_LOC_UNSPECIFIED:t->location;
    if (av_frame_get_buffer(f,0)<0) { av_frame_free(&f); return NULL; }
    for (int k=0;k<AV_NUM_DATA_POINTERS;++k) if (f->buf[k]) {
        uint8_t *p=f->buf[k]->data;
        if (pattern==0) memset(p,0,f->buf[k]->size);
        else for (size_t j=0;j<f->buf[k]->size;++j) p[j]=(uint8_t)(pattern*(j*53+9));
    }
    for (int k=rgb?3:0;k<(rgb?4:3);k++) {
        int plane=rgb?0:k;
        if (signs&(1<<k)) {
            f->data[plane]+=(ptrdiff_t)(t->height[k]-1)*f->linesize[plane];
            f->linesize[plane]=-f->linesize[plane];
        }
    }
    return f;
}

static void rows(const struct PlanarTrial *t,AVFrame *f,bool rgb,const uint8_t *in,uint8_t *out) {
    for (int k=rgb?3:0;k<(rgb?4:3);++k) {
        int p=rgb?0:k;
        for (int j=0;j<t->height[k];++j) {
            uint8_t *row=f->data[p]+(ptrdiff_t)j*f->linesize[p];
            if (in) { memcpy(row,in,t->width[k]); in+=t->width[k]; }
            else if (out) { memcpy(out,row,t->width[k]); out+=t->width[k]; }
            else memset(row,t->fill,t->width[k]);
        }
    }
}

static SwsContext *context(void) {
    SwsContext *ctx=sws_alloc_context(); if (ctx) ctx->threads=1;
    return ctx;
}

int planar_native_arithmetic(void) {
#if ARCH_X86_64 && HAVE_MMXEXT_INLINE
#if HAVE_X86ASM
    if (av_get_cpu_flags() & AV_CPU_FLAG_SSSE3) return VIVE_SWS_X86_SSSE3;
#endif
    if (av_get_cpu_flags() & AV_CPU_FLAG_MMXEXT) return VIVE_SWS_X86_MMXEXT;
#elif ARCH_AARCH64 && HAVE_NEON
    if (av_get_cpu_flags() & AV_CPU_FLAG_NEON) return VIVE_SWS_AARCH64;
#endif
    return VIVE_SWS_PORTABLE;
}

void planar_policy(int arithmetic) {
    av_log_set_level(AV_LOG_ERROR);
    int flags=arithmetic?-1:0;
#if ARCH_X86
    if (arithmetic==VIVE_SWS_X86_MMXEXT)
        flags=AV_CPU_FLAG_MMX|AV_CPU_FLAG_MMXEXT|AV_CPU_FLAG_CMOV|AV_CPU_FLAG_SSE|AV_CPU_FLAG_SSE2;
#endif
    av_force_cpu_flags(flags);
}

void planar_close(struct PlanarTrial *t) {
    if (!t) return;
    av_frame_free(&t->input);
    for (int i=0;i<3;++i) av_frame_free(&t->out[i]);
    sws_free_context(&t->ctx);
    free(t);
}

struct PlanarTrial *planar_open(int w,int h,int sub,int layout,int range,int matrix,int loc,
                                int arithmetic,int inverse,int signs,const uint8_t *src,uint8_t fill,unsigned pattern) {
    struct PlanarTrial *t=calloc(1,sizeof(*t)); if (!t) return NULL;
    t->w=w; t->h=h; t->sub=sub; t->layout=layout; t->range=range; t->matrix=matrix;
    t->location=loc; t->arithmetic=arithmetic; t->inverse=inverse; t->fill=fill;
    t->width[0]=w; t->width[1]=t->width[2]=sub==2?w:(w+1)/2; t->width[3]=w*(layout<2?3:4);
    t->height[0]=t->height[3]=h; t->height[1]=t->height[2]=sub? h:(h+1)/2;
    /* Stock's unscaled BGR24 routine shares one pitch between U and V. Check
     * arbitrary signed layouts against canonically oriented stock chroma here. */
    int stock_signs=inverse && sub==0 && layout==1 && range!=2 && !(w&1)? signs&~6: signs;
    t->ctx=context(); t->input=allocate_frame(t,inverse,signs,pattern);
    if (!t->ctx || !t->input) goto fail;
    rows(t,t->input,inverse,src,NULL);
    for (int i=0;i<3;i++) {
        t->out[i]=allocate_frame(t,!inverse,i==CHECKED?signs:stock_signs,0);
        if (!t->out[i]) goto fail;
        rows(t,t->out[i],!inverse,NULL,NULL);
    }
    return t;
fail: planar_close(t); return NULL;
}

static bool checked(struct PlanarTrial *t,bool backing) {
    AVFrame *y=t->inverse?t->out[CHECKED]:t->input;
    AVFrame *rgb=t->inverse?t->input:t->out[CHECKED];
    uint8_t *base[4];size_t size[4];int stride[4];
    for (int p=0;p<4;++p) {
        AVFrame *f=p==3?rgb:y;int k=p==3?0:p;
        stride[p]=f->linesize[k];
        ptrdiff_t last=(ptrdiff_t)stride[p]*(t->height[p]-1);
        base[p]=f->data[k]+(last<0?last:0);
        size[p]=(size_t)(last<0?-last:last)+(size_t)t->width[p];
        if (backing && p==3 && t->inverse) {
            AVBufferRef *buffer=av_frame_get_plane_buffer(rgb,0);
            size[p]=buffer->size-(size_t)(base[p]-buffer->data);
        }
    }
#define SETTINGS t->sub,t->layout,t->matrix,t->range,t->location,t->arithmetic,t->w,t->h
    if (!t->inverse) return vive_sws_planar_rgb(base[0],size[0],base[1],size[1],base[2],size[2],base[3],size[3],
                  SETTINGS,stride[0],stride[1],stride[2],stride[3],&t->published[0]) && t->published[0]==size[3];
    return vive_sws_rgb_planar(base[3],size[3],base[0],size[0],base[1],size[1],base[2],size[2],SETTINGS,
             stride[3],stride[0],stride[1],stride[2],&t->published[0],&t->published[1],&t->published[2]) &&
             t->published[0]==size[0] && t->published[1]==size[1] && t->published[2]==size[2];
#undef SETTINGS
}

int planar_run(struct PlanarTrial *t,int arm,uint8_t *result) {
    bool ok;
    if (arm==CHECKED || arm==CHECKED_BACKING) { ok=checked(t,arm==CHECKED_BACKING); arm=CHECKED; }
    else {
        SwsContext *ctx=arm==REUSED?t->ctx:context();
        ok=ctx && sws_scale_frame(ctx,t->out[arm],t->input)>=0;
        if (arm==FRESH) sws_free_context(&ctx);
    }
    if (ok && result) rows(t,t->out[arm],!t->inverse,NULL,result);
    return ok;
}

static uint64_t now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts);
    return (uint64_t)ts.tv_sec*1000000000+ts.tv_nsec;
}

uint64_t planar_measure(struct PlanarTrial *t,int arm,int repeats) {
    uint64_t start=now_ns();
    for (int i=0;i<repeats;++i) if (!planar_run(t,arm,NULL)) return 0;
    return now_ns()-start;
}

#ifdef PLANAR_SANITIZE
#include <stdio.h>
static unsigned attempts,deny,live;
void *planar_calloc(size_t n,size_t s) {
    if (++attempts==deny) return NULL;
    void *p=calloc(n,s); live+=p!=NULL; return p;
}
void planar_free(void *p) { if (p) --live; free(p); }

int main(int argc,char **argv) {
    if (argc!=10) return 2;
    int w=atoi(argv[1]),h=atoi(argv[2]),sub=atoi(argv[3]),layout=atoi(argv[4]),range=atoi(argv[5]);
    int inverse=atoi(argv[6]),signs=atoi(argv[7]),arithmetic=atoi(argv[8]),loc=atoi(argv[9]);
    size_t yuv=(size_t)w*h+2*(size_t)(sub==2?w:(w+1)/2)*(sub?h:(h+1)/2), rgb=(size_t)w*h*(layout<2?3:4);
    size_t ns=inverse?rgb:yuv, nd=inverse?yuv:rgb;uint8_t *s=malloc(ns),*gold=malloc(nd),*out=malloc(nd);
    if (!s || !gold || !out) return 1;
    for (size_t i=0;i<ns;++i) s[i]=(uint8_t)(((i*i+19*i)*23+i/7)&255);
    planar_policy(arithmetic);
    struct PlanarTrial *t=planar_open(w,h,sub,layout,range,2,loc,arithmetic,inverse,signs,s,211,17);
    if (!t || !planar_run(t,REUSED,gold) || !planar_run(t,CHECKED,out) || live || memcmp(gold,out,nd)) return 1;
    unsigned allocations=attempts;
    for (unsigned i=1;i<=allocations;i++) {
        rows(t,t->out[CHECKED],!inverse,NULL,NULL);
        attempts=0;deny=i;t->published[0]=81;t->published[1]=82;t->published[2]=83;
        if (checked(t,false) || attempts!=i || live || t->published[0]!=81 || t->published[1]!=82 || t->published[2]!=83) return 1;
        rows(t,t->out[CHECKED],!inverse,NULL,out);
        for (size_t j=0;j<nd;j++) if (out[j]!=211) return 1;
    }
    planar_close(t);free(s);free(gold);free(out);printf("%u\n",allocations);return 0;
}
#endif
