/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/avcodec_internal.h"
#include "libavcodec/codec_internal.h"
#include "libavutil/avassert.h"
#include "libavutil/dict.h"
#include "libavutil/mem.h"

static int released;
static void finish(void *arg, uint8_t *data) { (void)arg;released++;av_free(data); }
static void state(const char *label, AVCodecContext *c, int rc)
{
    printf("%s %d %d %d %d %d %dx%d %dx%d %d:%d %d/%d %d %d %"PRId64" %d %d %d %d %d %d\n",
           label, rc, avcodec_is_open(c), !!c->codec, c->codec_type, c->codec_id, c->width,c->height,
           c->coded_width,c->coded_height,c->sample_aspect_ratio.num,c->sample_aspect_ratio.den,
           c->time_base.num,c->time_base.den,c->sample_rate,c->ch_layout.nb_channels,c->bit_rate,
           !!c->internal, !!c->priv_data, c->active_thread_type, !!c->hw_device_ctx, !!c->hw_frames_ctx, released);
}

static void configure(AVCodecContext *c,const AVCodec *codec)
{
    const void *values=NULL;int n;
    c->thread_count=1;c->thread_type=0;c->strict_std_compliance=FF_COMPLIANCE_EXPERIMENTAL;
    if(codec->type==AVMEDIA_TYPE_VIDEO) {
        c->width=32;c->height=24;c->time_base=(AVRational){1,25};
        if (avcodec_get_supported_config(c,codec,AV_CODEC_CONFIG_PIX_FORMAT,0,&values,&n)==0 && n)
            c->pix_fmt=*(const enum AVPixelFormat *)values;
        else c->pix_fmt=AV_PIX_FMT_YUV420P;
    } else if(codec->type==AVMEDIA_TYPE_AUDIO) {
        c->sample_rate=44100;c->time_base=(AVRational){1,44100};
        av_channel_layout_default(&c->ch_layout,2);
        if(avcodec_get_supported_config(c,codec,AV_CODEC_CONFIG_SAMPLE_FORMAT,0,&values,&n)==0 && n)
            c->sample_fmt=*(const enum AVSampleFormat *)values;
        else c->sample_fmt=AV_SAMPLE_FMT_S16;
    }
}

static void codec_life(const AVCodec *codec)
{
    AVCodecContext *c=avcodec_alloc_context3(codec);
    AVFrame *frame=av_frame_alloc();
    AVDictionary *options=NULL; const AVDictionaryEntry *e=NULL;
    av_assert0(c && frame);configure(c,codec);
    av_dict_set(&options,"unclaimed","keep",0);av_dict_set(&options,"threads","1",0);
    int rc=avcodec_open2(c,NULL,&options);
    printf("codec %s\n",codec->name);state("open",c,rc);
    while((e=av_dict_iterate(options,e))) printf("left %s %s\n",e->key,e->value);
    av_dict_free(&options);
    frame->width=9;frame->height=11;
    rc=avcodec_receive_frame(c,frame);
    printf("receive %d %d %d\n",rc,frame->width,frame->height);
    if (avcodec_is_open(c)) {
        state("twice",c,avcodec_open2(c,NULL,NULL));
        avcodec_flush_buffers(c);
        c->hw_device_ctx=av_buffer_create(av_malloc(2),2,finish,NULL,0);
        c->hw_frames_ctx=av_buffer_create(av_malloc(3),3,finish,NULL,0);
        av_assert0(c->hw_device_ctx && c->hw_frames_ctx);
    }
    ff_codec_close(c);state("closed",c,0);
    ff_codec_close(c);
    configure(c,codec);rc=avcodec_open2(c,codec,NULL);state("reopen",c,rc);
    avcodec_free_context(&c);av_frame_free(&frame);av_assert0(!c);
}

static void refusal(const AVCodec *codec, int issue)
{
    AVCodecContext *c=avcodec_alloc_context3(codec);AVDictionary *options=NULL;
    av_assert0(c);configure(c,codec);
    switch(issue) {
    case 0: c->extradata_size=-1;break;
    case 1: c->codec_id=AV_CODEC_ID_TEXT;break;
    case 2: c->codec_type=AVMEDIA_TYPE_DATA;break;
    case 3: av_dict_set(&options,"codec_whitelist","absent",0);break;
    case 4: av_dict_set(&options,"threads","not_a_number",0);break;
    case 5: c->sample_rate=-1;break;
    case 6: c->block_align=-7;break;
    case 7: c->width=64;c->height=33;c->max_pixels=96;break;
    case 8: c->sample_aspect_ratio=(AVRational){-19,3};break;
    case 9: c->ch_layout=(AVChannelLayout){.order=AV_CHANNEL_ORDER_UNSPEC,.nb_channels=600};break;
    case 10:c->bits_per_coded_sample=-4;break;
    }
    av_dict_set(&options,"unknown","left",0);
    int rc=avcodec_open2(c,codec,&options);
    printf("issue %d left %d ",issue,av_dict_count(options));state("result",c,rc);
    avcodec_free_context(&c);av_dict_free(&options);
}

static int subtitles(int incomplete)
{
    AVSubtitle s={.num_rects=3,.start_display_time=52,.end_display_time=75,.pts=21};
    s.rects=av_calloc(s.num_rects,sizeof(*s.rects));av_assert0(s.rects);
    for(unsigned i=0;i<s.num_rects;i++) {
        if (incomplete && i==1) continue;
        AVSubtitleRect *r=s.rects[i]=av_mallocz(sizeof(*r));av_assert0(r);
        r->ass=av_strdup("dialogue");r->text=av_strdup("caption");
        for(int j=0;j<4;j++) r->data[j]=av_mallocz(3+j);
    }
    avsubtitle_free(&s);
    printf("subtitle %u %u %u %"PRId64" %d\n",s.num_rects,s.start_display_time,s.end_display_time,s.pts,!!s.rects);
    return !!s.rects || s.num_rects;
}
static int experimental(void)
{
    FFCodec c={.p.name="unregistered",.p.id=AV_CODEC_ID_NONE,.p.type=AVMEDIA_TYPE_VIDEO,.p.capabilities=AV_CODEC_CAP_EXPERIMENTAL,.is_decoder=1};
    AVCodecContext *ctx=avcodec_alloc_context3(&c.p);av_assert0(ctx);
    int rc=avcodec_open2(ctx,&c.p,NULL);
    int expected=rc==AVERROR_EXPERIMENTAL && !avcodec_is_open(ctx);
    state("experimental",ctx,rc);avcodec_free_context(&ctx);
    return !expected;
}

static int callback_mode, initialized, closed, flushed;
static int codec_init(AVCodecContext *c)
{
    initialized++;
    c->delay=3;
    if(callback_mode==2) c->bits_per_coded_sample=-1;
    return callback_mode==1 ? AVERROR(EIO) : 0;
}
static int codec_close(AVCodecContext *c) { (void)c;closed++;return 0; }
static void codec_flush(AVCodecContext *c) { (void)c;flushed++; }
static int mock_decode(AVCodecContext *c,AVFrame *frame,int *got,AVPacket *pkt)
{ (void)c;(void)frame;*got=0;return pkt->size; }
static void callback_cases(void)
{
    for(int cleanup=0;cleanup<2;cleanup++) for(callback_mode=0;callback_mode<3;callback_mode++){
        FFCodec codec={.p.name="mock-video", .p.type=AVMEDIA_TYPE_VIDEO, .p.id=AV_CODEC_ID_RAWVIDEO, .is_decoder=1,
                       .cb_type=FF_CODEC_CB_TYPE_DECODE, .cb.decode=mock_decode, .init=codec_init, .close=codec_close,
                       .flush=codec_flush, .caps_internal=FF_CODEC_CAP_NOT_INIT_THREADSAFE|(cleanup?FF_CODEC_CAP_INIT_CLEANUP:0)};
        AVCodecContext *c=avcodec_alloc_context3(&codec.p);av_assert0(c);
        configure(c,&codec.p); initialized=closed=flushed=0;
        int rc=avcodec_open2(c,&codec.p,NULL);
        if(rc==0) avcodec_flush_buffers(c);
        ff_codec_close(c);avcodec_free_context(&c);
        printf("callback lifecycle %d %d %d %d %d %d\n",cleanup,callback_mode,rc,initialized,closed,flushed);
    }
}
static void allocation_cases(const AVCodec *codec)
{
    const size_t limits[]={1,32,64,127,255,511,767,1023,1535,2047,3071,4095,8191,16383,65535,131071,1048575};
    for(unsigned i=0;i<sizeof(limits)/sizeof(*limits);i++){
        AVCodecContext *c=avcodec_alloc_context3(codec);av_assert0(c);configure(c,codec);
        av_max_alloc(limits[i]);int rc=avcodec_open2(c,codec,NULL);av_max_alloc(SIZE_MAX);
        printf("limit %zu ",limits[i]);state("stage",c,rc);avcodec_free_context(&c);
    }
}

int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if(argc>1 && !strcmp(argv[1],"partial-subtitle")) return subtitles(1);
    if(argc>1 && !strcmp(argv[1],"experimental")) return experimental();
    AVCodecContext *none=avcodec_alloc_context3(NULL);av_assert0(none);
    if(argc>1 && !strcmp(argv[1],"unopened-flush")) { avcodec_flush_buffers(none);avcodec_free_context(&none);return 0; }
    state("absent",none,avcodec_open2(none,NULL,NULL));avcodec_free_context(&none);
    void *iter=NULL;const AVCodec *codec;
    while((codec=av_codec_iterate(&iter))) codec_life(codec);
    const AVCodec *video=avcodec_find_decoder(AV_CODEC_ID_RAWVIDEO);
    const AVCodec *audio=avcodec_find_decoder(AV_CODEC_ID_PCM_S16LE);
    if(video) for(int i=0;i<=10;i++) refusal(video,i);
    if(audio) for(int i=0;i<=10;i++) refusal(audio,i);
    callback_cases();
    if(video) allocation_cases(video);
    if(audio) allocation_cases(audio);
    return subtitles(0);
}
