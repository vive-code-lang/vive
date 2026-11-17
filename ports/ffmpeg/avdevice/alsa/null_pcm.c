/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <alsa/asoundlib.h>
#include "libavdevice/avdevice.h"
#include "libavdevice/alsa.h"
#include "libavformat/demux.h"
#include "libavformat/mux.h"
#include "libavutil/opt.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum Mode { NORMAL, SHORT, STARVE, ZERO, XRUN, HALF };
static enum Mode mode;
static size_t total, calls, prepared, frame_bytes;
static uint8_t wire[4096];
static int64_t wall=100000000;
static void require(int b,const char *why) { if (!b) {fprintf(stderr,"ALSA null fixture: %s\n",why);exit(1);} }
int __real_snd_pcm_open(snd_pcm_t **pcm,const char *name,snd_pcm_stream_t dir,int flags);
int __wrap_snd_pcm_open(snd_pcm_t **pcm,const char *name,snd_pcm_stream_t dir,int flags)
{
    require(!strcmp(name,"null"),"only the alsa-lib null endpoint may open");
    return __real_snd_pcm_open(pcm,name,dir,flags);
}
int __wrap_snd_pcm_prepare(snd_pcm_t *pcm) {prepared++;return 0;}
int __wrap_snd_pcm_delay(snd_pcm_t *s,snd_pcm_sframes_t *delay) {*delay=2;return 0;}
int64_t __wrap_av_gettime(void) { return wall; }
static snd_pcm_sframes_t step(snd_pcm_uframes_t frames)
{
    calls++;
    if (mode==STARVE || (mode==HALF && calls==2)) return -EAGAIN;
    if (mode==ZERO) return 0;
    if (mode==XRUN && calls==1) return -EPIPE;
    if ((mode==SHORT || (mode==HALF && calls==1)) && frames>2) return 2;
    return frames;
}
snd_pcm_sframes_t __wrap_snd_pcm_readi(snd_pcm_t *h,void *buf,snd_pcm_uframes_t frames)
{
    snd_pcm_sframes_t ret=step(frames);
    if (ret>0) {
        for(size_t i=0;i<(size_t)ret*frame_bytes;i++)((uint8_t*)buf)[i]=(total+i)*7+13;
        total+=(size_t)ret*frame_bytes;
    }
    return ret;
}
snd_pcm_sframes_t __wrap_snd_pcm_writei(snd_pcm_t *h,const void *buf,snd_pcm_uframes_t frames)
{
    snd_pcm_sframes_t ret=step(frames);
    if (ret>0) {
        require(total+ret*frame_bytes<=sizeof(wire),"fake PCM write storage");
        memcpy(wire+total,buf,ret*frame_bytes);total+=ret*frame_bytes;
    }
    return ret;
}

static void capture(int scenario)
{
    const FFInputFormat *d=ffifmt(av_find_input_format("alsa"));
    AVFormatContext *ctx=avformat_alloc_context();
    require(d!=NULL,"registered ALSA capture");
    ctx->iformat=&d->p;ctx->url=av_strdup("null");ctx->priv_data=av_mallocz(d->priv_data_size);
    *(const AVClass **)ctx->priv_data=d->p.priv_class;
    av_opt_set_defaults(ctx->priv_data);
    require(!d->read_header(ctx),"null PCM capture header");
    AlsaData *s=ctx->priv_data;
    s->period_size=8;
    frame_bytes=s->frame_size;
    require(frame_bytes==4 && s->sample_rate==48000,"capture format");
    AVPacket *p=av_packet_alloc();
    mode=scenario;total=calls=prepared=0;
    if (scenario==STARVE || scenario==ZERO || scenario==HALF) {
        require(d->read_packet(ctx,p)==AVERROR(EAGAIN) && p->size==0,"capture EAGAIN without publishing partial data");
        mode=NORMAL;
    }
    require(d->read_packet(ctx,p)==0 && p->size==32,"complete captured period");
    for(int i=0;i<p->size;i++)require(p->data[i]==(uint8_t)(13+i*7),"captured frame order");
    require(p->pts==wall-208,"capture timestamp accounts for full period and device delay");
    if (scenario==XRUN) require(prepared==1,"capture overrun recovery");
    printf("capture %d %d %"PRId64"\n",scenario,p->size,p->pts);
    av_packet_free(&p);d->read_close(ctx);avformat_free_context(ctx);
}

static void playback(int input_mode,int channels)
{
    AVFormatContext *ctx=NULL;
    require(!avformat_alloc_output_context2(&ctx,NULL,"alsa","null"),"registered ALSA playback");
    const FFOutputFormat *d=ffofmt(ctx->oformat);
    AVStream *st=avformat_new_stream(ctx,NULL);AVCodecParameters *p=st->codecpar;
    p->codec_type=AVMEDIA_TYPE_AUDIO;p->codec_id=AV_CODEC_ID_PCM_S16LE;p->format=AV_SAMPLE_FMT_S16;p->sample_rate=48000;
    av_channel_layout_default(&p->ch_layout,channels);
    require(!d->write_header(ctx),"null PCM playback header");
    AlsaData *s=ctx->priv_data;
    frame_bytes=s->frame_size;require(frame_bytes==channels*2,"playback shape");
    uint8_t src[5*8*2];for(int i=0;i<sizeof(src);i++)src[i]=(i*11+7)&255;
    AVPacket packet={.data=src,.size=5*frame_bytes,.dts=100,.duration=0};
    total=calls=prepared=0;mode=input_mode;
    int ret=d->write_packet(ctx,&packet);
    if (input_mode==STARVE || input_mode==ZERO) {
        require(ret==AVERROR(EAGAIN) && !total,"explicit playback backpressure");
        mode=NORMAL;ret=d->write_packet(ctx,&packet);
    }
    require(!ret && total==5*frame_bytes,"all submitted frames delivered");
    static const int pick[]={0,1,4,5,2,3,6,7};
    for(int f=0;f<5;f++)for(int c=0;c<channels;c++) {
        int index=channels==2?c:pick[c];
        require(!memcmp(wire+(f*channels+c)*2,src+(f*channels+index)*2,2),"ALSA channel order");
    }
    if(input_mode==XRUN) require(prepared==1,"playback underrun recovery");
    int64_t pts,when;d->get_output_timestamp(ctx,0,&pts,&when);
    require(pts==103 && when==wall,"output timestamp");
    require(d->write_uncoded_frame(ctx,0,NULL,AV_WRITE_UNCODED_FRAME_QUERY)==0,"interleaved uncoded supported");
    p->format=AV_SAMPLE_FMT_S16P;
    require(d->write_uncoded_frame(ctx,0,NULL,AV_WRITE_UNCODED_FRAME_QUERY)==AVERROR(EINVAL),"planar uncoded rejected");
    p->format=AV_SAMPLE_FMT_S16;
    AVFrame *f=av_frame_alloc();f->data[0]=src;f->nb_samples=2;f->pkt_dts=400;f->duration=5;
    mode=NORMAL;require(d->write_uncoded_frame(ctx,0,&f,0)==0,"write uncoded frame");
    d->get_output_timestamp(ctx,0,&pts,&when);require(pts==403,"uncoded duration");
    av_frame_free(&f);
    printf("playback %d %d %zu %"PRId64"\n",input_mode,channels,total,pts);
    d->write_trailer(ctx);avformat_free_context(ctx);
}
int main(int argc,char **argv)
{
    if(argc!=2)return 2;
    avdevice_register_all();
    if(!strcmp(argv[1],"paired")) {
        capture(NORMAL);capture(STARVE);capture(XRUN);
        playback(NORMAL,2);playback(XRUN,6);playback(STARVE,2);
    } else {
        capture(ZERO);capture(HALF);capture(SHORT);
        playback(ZERO,2);playback(SHORT,8);
    }
    return 0;
}
