/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/avassert.h"
#include "libavutil/pixdesc.h"

static void quiet(void *ptr,int level,const char *fmt,va_list args)
{ (void)ptr;(void)level;(void)fmt;(void)args; }

static void output(AVCodecContext *c,int capacity,int encode)
{
    uint8_t data[388];
    memset(data,0xca,sizeof(data));
    avcodec_string((char *)data+1,capacity,c,encode);
    size_t n=capacity>0 ? (size_t)capacity : 0;
    av_assert0(data[0]==0xca && data[n+1]==0xca);
    fwrite(data,1,n+2,stdout);
}
static void depths(AVCodecContext *c)
{
    const AVPixFmtDescriptor *d=NULL;
    c->codec_type=AVMEDIA_TYPE_VIDEO;c->codec_id=AV_CODEC_ID_RAWVIDEO;
    c->width=17;c->height=31;c->time_base=(AVRational){-9,24};
    while((d=av_pix_fmt_desc_next(d))){
        c->pix_fmt=av_pix_fmt_desc_get_id(d);
        for(int delta=-1;delta<=1;delta++){
            c->bits_per_raw_sample=d->comp[0].depth+delta;
            output(c,128,0);
        }
    }
}
static void detailed(AVCodecContext *c)
{
    static const AVCodec alias={ .name="configuration alias" };
    int levels[]={AV_LOG_QUIET,AV_LOG_INFO,AV_LOG_VERBOSE,AV_LOG_DEBUG};
    const char *separators[]={NULL," | ","\n  ",""};
    c->codec=&alias;c->codec_id=AV_CODEC_ID_H264;c->profile=100;c->refs=2;c->codec_tag=0x446f4301;
    c->width=353;c->height=237;c->coded_width=368;c->coded_height=240;c->time_base=(AVRational){600,18000};
    c->pix_fmt=AV_PIX_FMT_YUV420P10BE;c->bits_per_raw_sample=7;c->sample_aspect_ratio=(AVRational){4,3};
    c->sample_fmt=AV_SAMPLE_FMT_S32P;c->sample_rate=44100;av_channel_layout_default(&c->ch_layout,6);
    c->qmin=3;c->qmax=11;c->initial_padding=13;c->trailing_padding=5;
    c->flags=AV_CODEC_FLAG_PASS1|AV_CODEC_FLAG_PASS2;c->bit_rate=1234567;c->rc_max_rate=9000000;
#if FF_API_CODEC_PROPS
    c->properties=FF_CODEC_PROPERTY_CLOSED_CAPTIONS|FF_CODEC_PROPERTY_LOSSLESS|FF_CODEC_PROPERTY_FILM_GRAIN;
#endif
    for(unsigned i=0;i<4;i++){
        av_log_set_level(levels[i]);c->dump_separator=(uint8_t *)separators[i];
        for(int m=AVMEDIA_TYPE_UNKNOWN;m<=AVMEDIA_TYPE_NB;m++){
            c->codec_type=m;
            for(int form=0;form<3;form++){
                c->color_range=form==0 ? AVCOL_RANGE_UNSPECIFIED : AVCOL_RANGE_JPEG;
                c->colorspace=form==0 ? AVCOL_SPC_UNSPECIFIED : AVCOL_SPC_BT709;
                c->color_primaries=form==0 ? AVCOL_PRI_UNSPECIFIED : AVCOL_PRI_BT709;
                c->color_trc=form==0 ? AVCOL_TRC_UNSPECIFIED : form==1 ? AVCOL_TRC_BT709 : AVCOL_TRC_SMPTE2084;
                c->chroma_sample_location=form ? AVCHROMA_LOC_TOPLEFT : AVCHROMA_LOC_UNSPECIFIED;
                c->field_order=(enum AVFieldOrder)((form+2*i)%8);
                for(int encode=0;encode<=1;encode++){
                    output(c,384,encode);
                    if(m==AVMEDIA_TYPE_VIDEO && i==2)
                        for(int n=-1;n<258;n++) output(c,n,encode);
                }
            }
        }
    }
    c->dump_separator=NULL;c->codec=NULL;
}
static void audio_rates(AVCodecContext *c)
{
    c->codec_type=AVMEDIA_TYPE_AUDIO;
    enum AVCodecID ids[]={AV_CODEC_ID_PCM_S16LE,AV_CODEC_ID_FLAC,AV_CODEC_ID_NONE};
    int counts[]={0,1,24,INT_MAX};
    int64_t rates[]={0,-2025,2033,0x7000000000000000LL};
    for(unsigned id=0;id<3;id++) for(int fmt=-1;fmt<=AV_SAMPLE_FMT_NB;fmt++) for(unsigned i=0;i<4;i++){
        c->codec_id=ids[id];c->sample_fmt=fmt;c->sample_rate=counts[i]?counts[i]:44100;
        c->ch_layout=(AVChannelLayout){.order=AV_CHANNEL_ORDER_UNSPEC,.nb_channels=counts[3-i]};
        c->bits_per_raw_sample=(i==1)?0:16;c->bit_rate=rates[i];c->rc_max_rate=rates[(i+1)%4];
        output(c,128,i%2);
    }
}
static AVCodecContext *logged_context;
static int reopened;
static void change_media(void *ptr,int level,const char *fmt,va_list args)
{
    (void)ptr; (void)level; (void)args;
    if(strstr(fmt,"not in the full list")){
        reopened++;
        logged_context->codec_type=AVMEDIA_TYPE_AUDIO;
        logged_context->dump_separator=(uint8_t *)"changed after lookup";
    }
}
static void reentrant(AVCodecContext *c)
{
    c->codec_id=(enum AVCodecID)0x123456;c->codec_type=AVMEDIA_TYPE_VIDEO;
    c->dump_separator=(uint8_t *)"initial separator";c->sample_rate=22050;c->sample_fmt=AV_SAMPLE_FMT_S16;
    logged_context=c;av_log_set_level(AV_LOG_WARNING);av_log_set_callback(change_media);
    output(c,194,0);
    av_log_set_callback(quiet);c->dump_separator=NULL;av_assert0(reopened==1);
}

int main(int argc,char **argv)
{
    av_log_set_callback(quiet);
    AVCodecContext *c=avcodec_alloc_context3(NULL);av_assert0(c);
    if(argc>1){
        char buf[256]={0};
        c->codec_type=AVMEDIA_TYPE_VIDEO;c->codec_id=AV_CODEC_ID_RAWVIDEO;c->width=31;c->height=17;
        c->pix_fmt=AV_PIX_FMT_YUV420P;av_log_set_level(AV_LOG_DEBUG);
        if(!strcmp(argv[1],"empty-timebase")) c->time_base=(AVRational){0,0};
        if(!strcmp(argv[1],"unknown-pixel")){
            c->time_base=(AVRational){1,24};c->pix_fmt=(enum AVPixelFormat)(AV_PIX_FMT_NB+33);c->bits_per_raw_sample=5;
        }
        avcodec_string(buf,sizeof(buf),c,0);puts(buf);avcodec_free_context(&c);
        return strstr(buf,"31x17") ? 0 : 1;
    }
    av_log_set_level(AV_LOG_DEBUG);depths(c);detailed(c);audio_rates(c);reentrant(c);
    avcodec_string(NULL,12,c,0);
    avcodec_free_context(&c);return 0;
}
