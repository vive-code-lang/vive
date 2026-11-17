/* Compare public libswscale calls, including padding and overlapping views. */
#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/buffer.h"
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"
#include "../test_guard.h"

#ifdef OBSERVE_PALETTE
#include <stdatomic.h>
_Atomic unsigned long palette_calls[3];
#endif
static const enum AVPixelFormat sources[] = {AV_PIX_FMT_PAL8, AV_PIX_FMT_RGB8, AV_PIX_FMT_BGR8,
    AV_PIX_FMT_RGB4_BYTE, AV_PIX_FMT_BGR4_BYTE, AV_PIX_FMT_GRAY8};
static const enum AVPixelFormat targets[] = {AV_PIX_FMT_RGB24, AV_PIX_FMT_BGR24, AV_PIX_FMT_RGBA,
    AV_PIX_FMT_BGRA, AV_PIX_FMT_ARGB, AV_PIX_FMT_ABGR, AV_PIX_FMT_GBRP, AV_PIX_FMT_GBRAP};

static AVFrame *picture(enum AVPixelFormat fmt, int width, int height, size_t bytes)
{
    AVFrame *frame = av_frame_alloc();
    if (!frame || !(frame->buf[0] = av_buffer_alloc(bytes))) abort();
    frame->format = fmt; frame->width = width; frame->height = height;
    return frame;
}

static void plane(AVFrame *f, int p, uint8_t *base, int stride, int inverted)
{
    f->data[p] = base + (inverted ? (f->height-1)*stride : 0);
    f->linesize[p] = inverted ? -stride : stride;
}

static void compare(int sf, int df, int width, int height, int layout, int method)
{
    enum AVPixelFormat from = sources[sf], to = targets[df];
    int planes = av_pix_fmt_count_planes(to), step = av_pix_fmt_desc_get(to)->comp[0].step;
    int pad = layout == 0 ? 0 : 7;
    size_t slot = (size_t)(4*width + 4*pad + 4)*height + 64;
    AVFrame *src = picture(from,width,height,slot + AVPALETTE_SIZE);
    AVFrame *dst = picture(to,width,height,FFMAX(4*slot,24+AVPALETTE_SIZE));
    struct SwsContext *ctx = method == 3 ? sws_alloc_context() : sws_getContext(width,height,from,width,height,to,SWS_BILINEAR,NULL,NULL,NULL);
    if (!ctx) abort();
    uint8_t *indices = (layout == 4 || layout == 5 ? dst : src)->buf[0]->data + 24;
    plane(src,0,indices,width + pad,layout & 1);
    if (from == AV_PIX_FMT_PAL8) src->data[1] = src->buf[0]->data + slot;
    if (layout == 7) src->data[1] = dst->buf[0]->data + 24;
    for (int p=0; p<planes; ++p) {
        uint8_t *base = dst->buf[0]->data + p*slot + 24;
        if (layout == 4 && p == 0) base = indices + 1;
        if (layout == 5 && p < 2) base = indices + (p ? 1 : -1);
        if (layout == 6 && p == 1) base = dst->buf[0]->data + 25;
        plane(dst,p,base,width*step + (p+1)*pad,layout & (1 << (p%2)));
    }
    memset(src->buf[0]->data,0x15,src->buf[0]->size);
    int dimensions[2] = {width,height};
    uint64_t size = sizeof(dimensions) + 2*(sizeof(int) + dst->buf[0]->size);
    fwrite(&size,sizeof(size),1,stdout);
    fwrite(dimensions,sizeof(dimensions),1,stdout);
    for (int pass=0; pass<2; ++pass) {
        memset(dst->buf[0]->data,0xa9,dst->buf[0]->size);
        for (int y=0; y<height; ++y)
            for (int x=0; x<width; ++x)
                src->data[0][y*src->linesize[0]+x] = 83*x + 71*y + 19*pass;
        if (src->data[1])
            for (int i=0; i<AVPALETTE_SIZE; ++i)
                src->data[1][i] = (i*47) ^ (i >> 3) ^ (pass*179);
        int status = 0;
        if (method == 3) status = sws_scale_frame(ctx,dst,src);
        else {
            for (int done=0; done<height;) {
                int count = method == 0 ? height : FFMIN(1 + (done&1),height-done);
                int y = method == 2 ? height-done-count : done;
                const uint8_t *input[4] = {src->data[0] + y*src->linesize[0],src->data[1]};
                int n = sws_scale(ctx,input,src->linesize,y,count,dst->data,dst->linesize);
                if (n < 0) { status = n; break; }
                status += n;
                done += count;
            }
        }
        if (status < 0) { fprintf(stderr,"%d -> %d layout=%d method=%d refused: %d\n",sf,df,layout,method,status); exit(2); }
        fwrite(&status,sizeof(status),1,stdout);
        fwrite(dst->buf[0]->data,1,dst->buf[0]->size,stdout);
    }
    sws_freeContext(ctx);
    av_frame_free(&src);
    av_frame_free(&dst);
}

/* The input has FFmpeg's documented 16 readable bytes. Every destination ends
 * exactly after its active pixels. The process exits after one guarded case. */
static int guard(int sf, int df, int width)
{
    int height = 3, planes = av_pix_fmt_count_planes(targets[df]);
    int bytes = width * av_pix_fmt_desc_get(targets[df])->comp[0].step;
    uint8_t *input = sws_test_guarded_end(height*width + 16);
    uint8_t *palette = sws_test_guarded_end(AVPALETTE_SIZE + 16);
    uint8_t *dst[4] = {0};
    int ss[4] = {width}, ds[4] = {0};
    for (int i=0; i<height*width+16; ++i) input[i] = 71*i + 255;
    for (int i=0; i<AVPALETTE_SIZE+16; ++i) palette[i] = 47*i ^ (i>>5);
    for (int i=0; i<planes; ++i) {
        dst[i] = sws_test_guarded_end(bytes*height);
        ds[i] = bytes;
    }
    const uint8_t *src[4] = {input,sf==0 ? palette : NULL};
    struct SwsContext *ctx = sws_getContext(width,height,sources[sf],width,height,targets[df],SWS_BILINEAR,NULL,NULL,NULL);
    if (!ctx || sws_scale(ctx,src,ss,0,height,dst,ds) != height) return 2;
    for (int p=0; p<planes; ++p) fwrite(dst[p],bytes,height,stdout);
    sws_freeContext(ctx);
    return 0;
}

int main(int argc,char **argv)
{
    int sf,df,w,h,layout,method;
    if (argc==5 && !strcmp(argv[1],"guard")) return guard(atoi(argv[2]),atoi(argv[3]),atoi(argv[4]));
    if (argc!=2) return 2;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    while (scanf("%d %d %d %d %d %d",&sf,&df,&w,&h,&layout,&method)==6) {
        compare(sf,df,w,h,layout,method);
        fflush(stdout);
    }
#ifdef OBSERVE_PALETTE
    fprintf(stderr,"palette calls %lu %lu %lu\n",palette_calls[0],palette_calls[1],palette_calls[2]);
#endif
    return 0;
}
