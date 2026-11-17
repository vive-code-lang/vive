/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/internal.h"
#include "libavutil/avassert.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"
#include "libavutil/refstruct.h"

static unsigned video_calls, audio_calls, occupied_errors;
static void observe(void *ctx,int level,const char *fmt,va_list args)
{
    if (strstr(fmt,"called on pic")) video_calls++;
    if (strstr(fmt,"called on frame")) audio_calls++;
    if (strstr(fmt,"pic->data[*]")) occupied_errors++;
}
static void release_codec(AVCodecContext *ctx) { av_refstruct_unref(&ctx->internal->pool); }
static void video(AVCodecContext *ctx, enum AVPixelFormat fmt, int width, int height)
{
    AVFrame *f=av_frame_alloc();
    ctx->pix_fmt=fmt; f->format=fmt; f->width=width; f->height=height;
    int status=avcodec_default_get_buffer2(ctx,f,AV_GET_BUFFER_FLAG_REF);
    printf("video %d/%d/%dx%d=%d",ctx->codec_id,fmt,width,height,status);
    for(int i=0;i<AV_NUM_DATA_POINTERS;i++){
        AVBufferRef *b=f->buf[i];
        if(b){
            printf(" %d:%d/%zu/%d",i,f->linesize[i],b->size,f->data[i]==b->data);
            av_assert0(b->size && f->data[i]);f->data[i][0]=0xa0+i;
        }else if(f->data[i]||f->linesize[i])printf(" empty%d/%d/%d",i,!!f->data[i],f->linesize[i]);
    }
    if(!status){
        void *pool=ctx->internal->pool;
        av_frame_unref(f); f->format=fmt; f->width=width; f->height=height;
        int again=avcodec_default_get_buffer2(ctx,f,0);
        printf(" reused=%d/%d",ctx->internal->pool==pool,again);
        for(int i=0;i<4&&f->buf[i];i++)printf("/%02x",f->data[i][0]);
    }
    printf(" inline=%d\n",f->extended_data==f->data);
    av_frame_free(&f);
}
static void audio(AVCodecContext *ctx,enum AVSampleFormat fmt,int channels,int samples)
{
    AVFrame *a=av_frame_alloc(), *b=av_frame_alloc();
    a->format=b->format=fmt; a->nb_samples=b->nb_samples=samples;
    av_channel_layout_default(&a->ch_layout,channels); av_channel_layout_default(&b->ch_layout,channels);
    int x=avcodec_default_get_buffer2(ctx,a,0); void *pool=ctx->internal->pool;
    int y=avcodec_default_get_buffer2(ctx,b,0);
    printf("audio %d/%d/%d=%d/%d cached=%d line=%d extra=%d inline=%d ",fmt,channels,samples,x,y,
           pool==ctx->internal->pool,a->linesize[0],a->nb_extended_buf,a->extended_data==a->data);
    if(!x && !y){
        int planes=av_sample_fmt_is_planar(fmt)?channels:1;
        for (int i=0;i<planes;i++) {
            AVBufferRef *ref=i<AV_NUM_DATA_POINTERS?a->buf[i]:a->extended_buf[i-AV_NUM_DATA_POINTERS];
            printf("%d/%zu/%d,",i,ref->size,a->extended_data[i]==ref->data && a->extended_data[i]!=b->extended_data[i]);
            a->extended_data[i][0]=i;
        }
    }
    putchar('\n'); av_frame_free(&a);av_frame_free(&b);
}
static void invalid_cases(AVCodecContext *ctx)
{
    AVFrame *f=av_frame_alloc(); uint8_t sentinel=99;
    ctx->codec_type=AVMEDIA_TYPE_VIDEO;ctx->codec_id=AV_CODEC_ID_RAWVIDEO;ctx->pix_fmt=AV_PIX_FMT_GRAY8;
    f->format=ctx->pix_fmt;f->width=31;f->height=8;f->data[2]=&sentinel;
    int occupied=avcodec_default_get_buffer2(ctx,f,0);
    printf("occupied=%d same=%d state=%d\n",occupied,f->data[2]==&sentinel,!!ctx->internal->pool);
    f->data[2]=NULL;f->data[7]=&sentinel;f->linesize[7]=123;
    av_assert0(!avcodec_default_get_buffer2(ctx,f,0));
    printf("tail=%d/%d\n",!f->data[7],f->linesize[7]);
    void *pool=ctx->internal->pool;
    AVFrame *other=av_frame_alloc();other->format=ctx->pix_fmt;other->width=79;other->height=23;
    av_max_alloc(1);int e=avcodec_default_get_buffer2(ctx,other,0);av_max_alloc(SIZE_MAX);
    printf("cache-refusal=%d retained=%d empty=%d\n",e,pool==ctx->internal->pool,other->buf[0]==NULL);
    av_assert0(!avcodec_default_get_buffer2(ctx,other,0));
    printf("replacement=%d held=%d\n",pool!=ctx->internal->pool,f->data[0]==f->buf[0]->data);
    av_frame_free(&other);av_frame_free(&f);
    ctx->codec_type=AVMEDIA_TYPE_AUDIO;ctx->codec_id=AV_CODEC_ID_PCM_S16LE;
    audio(ctx,AV_SAMPLE_FMT_NONE,2,23);audio(ctx,AV_SAMPLE_FMT_S16P,0,23);audio(ctx,AV_SAMPLE_FMT_S16,2,0);
}
static int extra_refusal(void)
{
    AVCodecInternal internal={0};AVCodecContext ctx={.codec_type=AVMEDIA_TYPE_AUDIO,.codec_id=AV_CODEC_ID_PCM_S16LE,.internal=&internal};
    AVFrame *warm=av_frame_alloc(),*f=av_frame_alloc();
    warm->format=f->format=AV_SAMPLE_FMT_S16P;warm->nb_samples=f->nb_samples=31;
    av_channel_layout_default(&warm->ch_layout,12);av_channel_layout_default(&f->ch_layout,12);
    av_assert0(!avcodec_default_get_buffer2(&ctx,warm,0));av_frame_free(&warm);
    av_max_alloc(64);int rc=avcodec_default_get_buffer2(&ctx,f,0);av_max_alloc(SIZE_MAX);
    int reusable=f->extended_data==f->data && f->extended_buf==NULL && !f->nb_extended_buf;
    printf("refused=%d extra=%d inline=%d reusable=%d\n",rc,f->nb_extended_buf,f->extended_data==f->data,reusable);
    fflush(stdout);av_frame_free(&f);release_codec(&ctx);
    return rc!=AVERROR(ENOMEM)||!reusable;
}
int main(int argc,char **argv)
{
    if(argc==2 && !strcmp(argv[1],"extended-refusal"))return extra_refusal();
    AVCodecInternal internal={0};AVCodecContext ctx={.codec_type=AVMEDIA_TYPE_VIDEO,.codec_id=AV_CODEC_ID_RAWVIDEO,.internal=&internal,.debug=FF_DEBUG_BUFFERS};
    av_log_set_callback(observe);
    const AVPixFmtDescriptor *desc=NULL;int formats=0;
    while((desc=av_pix_fmt_desc_next(desc))) {
        if(desc->flags&AV_PIX_FMT_FLAG_HWACCEL)continue;
        enum AVPixelFormat fmt=av_pix_fmt_desc_get_id(desc);
        video(&ctx,fmt,13,9);video(&ctx,fmt,79,35);formats++;
    }
    const enum AVCodecID codecs[]={AV_CODEC_ID_MPEG2VIDEO,AV_CODEC_ID_H264,AV_CODEC_ID_SVQ1,AV_CODEC_ID_FFV1,AV_CODEC_ID_MJPEG};
    const enum AVPixelFormat formats2[]={AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV422P10LE,AV_PIX_FMT_PAL8,AV_PIX_FMT_RGB24};
    for(int i=0;i<5;i++)for(int j=0;j<4;j++){
        ctx.codec_id=codecs[i];release_codec(&ctx);video(&ctx,formats2[j],7,3);video(&ctx,formats2[j],641,93);
    }
    release_codec(&ctx);ctx.codec_type=AVMEDIA_TYPE_AUDIO;ctx.codec_id=AV_CODEC_ID_PCM_S16LE;
    const int counts[]={1,2,8,9,12,21},samples[]={1,17,33,997};int audio_cases=0;
    for(int f=0;f<AV_SAMPLE_FMT_NB;f++)for(int ch=0;ch<6;ch++)for(int n=0;n<4;n++){
        audio(&ctx,f,counts[ch],samples[n]);audio_cases++;
    }
    invalid_cases(&ctx);release_codec(&ctx);
    printf("formats=%d audio=%d traces=%u/%u errors=%u\n",formats,audio_cases,video_calls,audio_calls,occupied_errors);
    return 0;
}
