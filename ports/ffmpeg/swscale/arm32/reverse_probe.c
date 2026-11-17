/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libswscale/swscale_internal.h"
#include "libavutil/cpu.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    _Alignas(16) uint8_t memory[12288];
    uint8_t *src, *y, *uv;
    int ss, ys, cs;
} Picture;
static void borrowed(void *opaque, uint8_t *data) {}
static uint32_t next(uint32_t *n) { return *n = *n * 1664525U + 1013904223U; }

static void layout(Picture *p, int w, int h, int sign, int overlay, int aligned)
{
    const int even = FFALIGN(h, 2);
    p->ss = 4 * w + 19;
    p->ys = aligned ? FFALIGN(w + 11, 4) : w + 11;
    p->cs = w + 9;
    p->src = p->memory + 1536;
    p->y = p->memory + 6144;
    p->uv = p->memory + 10240;
    if (overlay == 1) p->y = p->src + (aligned ? 8 : 9);
    if (overlay == 2) p->uv = p->src - 5;
    if (overlay == 3) { p->y = p->src + (aligned ? 4 : 2); p->uv = p->y + 23; }
    if (sign & 1) { p->src += (even - 1) * p->ss; p->ss = -p->ss; }
    if (sign & 2) { p->y += (even - 1) * p->ys; p->ys = -p->ys; }
    if (sign & 4) { p->uv += (even / 2 - 1) * p->cs; p->cs = -p->cs; }
}

static void one(int w, int h, int sign, int overlay, int trial, int accurate, int aligned)
{
    static Picture p;
    uint32_t random = 87159U * w + 719U * h + 37U * sign + 13U * overlay + trial;
    int32_t coeff[] = {8414,16519,3208,-4857,-9535,14392,14392,-12051,-2341};
    layout(&p,w,h,sign,overlay,aligned);
    for (size_t i=0; i<sizeof(p.memory); ++i) p.memory[i]=next(&random)>>24;
    if (trial) for (int i=0; i<9; ++i)
        coeff[i]=trial==1 ? (int16_t)(next(&random)>>16) : (int32_t)next(&random);
    SwsContext *api = sws_getContext(w, h, AV_PIX_FMT_RGBA, w, h, AV_PIX_FMT_NV12,
                                    SWS_POINT | (accurate ? SWS_ACCURATE_RND : 0), NULL,NULL,NULL);
    if (!api) abort();
    SwsInternal *c=sws_internal(api);
    memcpy(c->input_rgb2yuv_table,coeff,sizeof(coeff));
    const uint8_t *src[] = {p.src,NULL,NULL,NULL};
    uint8_t *dst[] = {p.y,p.uv,NULL,NULL};
    const int ds[] = {p.ys,p.cs,0,0}, ss[] = {p.ss,0,0,0};
    /* Direct rows preserve all accessible padding and aliases. The input and
     * both outputs live in one allocation, retained by each plane reference. */
    AVFrame *input=av_frame_alloc(),*output=av_frame_alloc();
    if (!input||!output) abort();
    AVBufferRef *back=av_buffer_create(p.memory,sizeof(p.memory),borrowed,NULL,0);
    if (!back) abort();
    input->format=AV_PIX_FMT_RGBA; input->width=w; input->height=h;
    output->format=AV_PIX_FMT_NV12; output->width=w; output->height=h;
    input->buf[0]=av_buffer_ref(back); output->buf[0]=av_buffer_ref(back);
    input->data[0]=p.src;input->linesize[0]=p.ss;
    output->data[0]=p.y;output->data[1]=p.uv;output->linesize[0]=p.ys;output->linesize[1]=p.cs;
    if(sws_frame_start(api,output,input)<0) abort();
    int ret=c->convert_unscaled(c,src,ss,0,h,dst,ds);
    fwrite(&ret,sizeof(ret),1,stdout);
    fwrite(p.memory,1,sizeof(p.memory),stdout);
    sws_frame_end(api);av_frame_free(&input);av_frame_free(&output);sws_freeContext(api);
    av_buffer_unref(&back);
}

int main(void)
{
    int w,h,s,o,t,a,aligned;
    while(scanf("%d%d%d%d%d%d%d",&w,&h,&s,&o,&t,&a,&aligned)==7) {
        one(w,h,s,o,t,a,aligned);
        fflush(stdout);
    }
    return ferror(stdout);
}
