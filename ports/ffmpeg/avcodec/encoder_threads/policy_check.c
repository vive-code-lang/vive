/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/frame_thread_encoder.h"
#include "libavcodec/internal.h"
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

static unsigned messages;
static void log_message(void *ctx,int level,const char *fmt,va_list args)
{
    if(strstr(fmt,"Forcing thread count to 1 for MJPEG"))messages|=1;
    if(strstr(fmt,"MJPEG CBR encoding"))messages|=2;
    if(strstr(fmt,"Forcing thread count to 1 for huffyuv"))messages|=4;
}
int main(void)
{
    av_cpu_force_count(4);av_log_set_level(AV_LOG_DEBUG);av_log_set_callback(log_message);
    enum AVCodecID ids[]={AV_CODEC_ID_MJPEG,AV_CODEC_ID_HUFFYUV,AV_CODEC_ID_FFVHUFF,AV_CODEC_ID_PNG,AV_CODEC_ID_RAWVIDEO};
    int ns[]={-1,0,1,3,65};
    for(unsigned k=0;k<sizeof(ids)/sizeof(*ids);k++) {
        const AVCodec *codec=avcodec_find_encoder(ids[k]);av_assert0(codec);
        for(unsigned j=0;j<sizeof(ns)/sizeof(*ns);j++)
        for(unsigned mask=0;mask<32;mask++){
            AVCodecContext *c=avcodec_alloc_context3(codec);AVCodecInternal in={0};av_assert0(c);
            c->internal=&in;c->thread_count=ns[j];c->thread_type=mask&1?FF_THREAD_FRAME:0;
            c->flags=(mask&2?AV_CODEC_FLAG_QSCALE:0)|(mask&4?AV_CODEC_FLAG_PASS1:0);
            if(c->priv_data && (ids[k]==AV_CODEC_ID_HUFFYUV || ids[k]==AV_CODEC_ID_FFVHUFF)) {
                av_opt_set_int(c->priv_data,"context",!!(mask&8),0);
                av_opt_set_int(c->priv_data,"non_deterministic",!!(mask&16),0);
            }
            messages=0;
            av_max_alloc(1);
            int rc=ff_frame_thread_encoder_init(c);
            av_max_alloc(SIZE_MAX);
            av_assert0(!in.frame_thread_encoder);
            printf("%u %d %u %d %d %u\n",k,ns[j],mask,c->thread_count,rc,messages);
            c->internal=NULL;avcodec_free_context(&c);
        }
    }
    return 0;
}
