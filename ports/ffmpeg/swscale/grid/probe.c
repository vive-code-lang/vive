/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale_internal.h"

static unsigned notifications;
static void geometry_log(void *opaque, int level, const char *fmt, va_list ap)
{
    if (level <= AV_LOG_PANIC) { vfprintf(stderr,fmt,ap); return; }
    if (!strstr(fmt,"chroma") && !strstr(fmt,"chroma interpolation") && !strstr(fmt,"no MMXEXT scaler"))
        return;
    if (!strstr(fmt,"Forcing") && !strstr(fmt,"Desired dithering") && !strstr(fmt,"Ordered dither")
        && !strstr(fmt,"half chroma resolution") && !strstr(fmt,"not yet implemented") && !strstr(fmt,"no MMXEXT scaler"))
        return;
    char message[200];
    vsnprintf(message,sizeof(message),fmt,ap);
    SwsInternal *c = opaque;
    printf(" event %d %d %d %d %s",level,c->opts.flags,c->opts.dither,c->chrDstHSubSample,message);
    notifications++;
}

static void grid(int sf, int df, int sw, int sh, int dw, int dh, int flags, int dither, int use_filter)
{
    SwsContext *s = sws_alloc_context();
    double taps[3] = {0.125,0.75,0.125};
    SwsVector vector = {taps,3};
    SwsFilter filter = {&vector,NULL,NULL,NULL};
    if (!s) abort();
    s->src_w=sw; s->src_h=sh; s->dst_w=dw; s->dst_h=dh;
    s->src_format=sf; s->dst_format=df; s->flags=flags; s->dither=dither; s->threads=1;
    printf("grid %d/%d %dx%d-%dx%d flags=%d dither=%d filter=%d\n",sf,df,sw,sh,dw,dh,flags,dither,use_filter);
    int ret = sws_init_context(s,use_filter?&filter:NULL,NULL);
    SwsInternal *c = sws_internal(s);
    printf(" result %d flags=%d dither=%d sub=%d,%d/%d,%d drop=%d align=%d sizes=%d,%d/%d,%d steps=%d,%d/%d,%d mmx=%d\n",
           ret,s->flags,s->dither,c->chrSrcHSubSample,c->chrSrcVSubSample,c->chrDstHSubSample,c->chrDstVSubSample,
           c->vChrDrop,c->dst_slice_align,c->chrSrcW,c->chrSrcH,c->chrDstW,c->chrDstH,
           c->lumXInc,c->lumYInc,c->chrXInc,c->chrYInc,c->canMMXEXTBeUsed);
    sws_free_context(&s);
}

int main(int argc, char **argv)
{
    if (argc!=3) return 2;
    int ordinary = !strcmp(argv[2],"ordinary");
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(geometry_log);
    const AVPixFmtDescriptor *desc=NULL;
    while ((desc=av_pix_fmt_desc_next(desc))) {
        enum AVPixelFormat fmt=av_pix_fmt_desc_get_id(desc);
        int yaf = fmt == AV_PIX_FMT_YAF32LE || fmt == AV_PIX_FMT_YAF32BE;
        if (sws_isSupportedInput(fmt) && (ordinary ? !yaf : !strcmp(desc->name,argv[2]))) {
            grid(fmt,AV_PIX_FMT_YUV420P,32,19,23,13,SWS_BILINEAR,SWS_DITHER_AUTO,0);
            grid(fmt,AV_PIX_FMT_YUV444P,32,17,64,25,SWS_FAST_BILINEAR,SWS_DITHER_BAYER,0);
            grid(fmt,AV_PIX_FMT_RGB24,33,17,32,11,SWS_BICUBIC|SWS_FULL_CHR_H_INP,SWS_DITHER_ED,0);
        }
        if (ordinary && sws_isSupportedOutput(fmt)) {
            grid(AV_PIX_FMT_YUV420P,fmt,32,17,23,13,SWS_BILINEAR,SWS_DITHER_AUTO,0);
            grid(AV_PIX_FMT_YUV444P,fmt,32,17,64,25,SWS_FAST_BILINEAR|SWS_FULL_CHR_H_INT,SWS_DITHER_BAYER,1);
            grid(AV_PIX_FMT_RGB24,fmt,32,17,24,11,SWS_BICUBIC,SWS_DITHER_AUTO,0);
        }
    }
    if (!ordinary) return 0;
    const int formats[]={AV_PIX_FMT_BGR4_BYTE,AV_PIX_FMT_RGB4_BYTE,AV_PIX_FMT_BGR8,AV_PIX_FMT_RGB8,
                         AV_PIX_FMT_RGB565LE,AV_PIX_FMT_RGB24,AV_PIX_FMT_GBRP,AV_PIX_FMT_YUV420P};
    for (int i=0;i<8;i++) for (int d=0;d<SWS_DITHER_NB;d++) for (int k=0;k<4;k++) {
        int extra=(k<<SWS_SRC_V_CHR_DROP_SHIFT) | (k&1 ? SWS_FULL_CHR_H_INT : 0)
                                                | (k&2 ? SWS_ERROR_DIFFUSION : 0);
        grid(AV_PIX_FMT_YUV420P,formats[i],32,19,24,13,SWS_POINT|extra,d,0);
    }
    const int widths[][2]={{16,32},{16,33},{32,32},{32,64},{32,65},{17,35},{32,16},{8,9}};
    for (int i=0;i<8;i++) for (int horizontal=0;horizontal<2;horizontal++) {
        grid(AV_PIX_FMT_YUV420P,AV_PIX_FMT_GRAY8,widths[i][0],17,widths[i][1],12,
             SWS_FAST_BILINEAR|SWS_PRINT_INFO,SWS_DITHER_AUTO,horizontal);
        grid(AV_PIX_FMT_GRAY8,AV_PIX_FMT_GRAY16LE,widths[i][0],17,widths[i][1],12,
             SWS_FAST_BILINEAR|SWS_PRINT_INFO,SWS_DITHER_AUTO,horizontal);
    }
    grid(AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV420P,1,1,1,10000,SWS_POINT,SWS_DITHER_AUTO,0);
    grid(AV_PIX_FMT_GRAY8,AV_PIX_FMT_GRAY8,1,32768,1,1,SWS_POINT,SWS_DITHER_AUTO,0);
    printf("notifications %u\n",notifications);
    return 0;
}
