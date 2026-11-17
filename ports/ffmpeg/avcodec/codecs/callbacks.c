/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile allcodecs.c with order: first experimental audio, second experimental
 * audio, stable audio, audio encoder, explicit-pixels video, computed-pixels video. */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavutil/avassert.h"

static const enum AVPixelFormat pixels[]={ AV_PIX_FMT_YUV420P, AV_PIX_FMT_NONE };
static const enum AVSampleFormat samples[]={ AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_NONE };
static const int rates[]={ 48000, 0 };
static const AVChannelLayout layouts[]={ AV_CHANNEL_LAYOUT_STEREO, {0} };
static unsigned events[32], calls;
static int nested;
static int describe(const AVCodecContext *ctx,const AVCodec *codec,enum AVCodecConfig kind,unsigned flags,
                    const void **out,int *count)
{
    (void)ctx; (void)flags;
    events[calls++]=kind;
    if(nested){
        nested=0;
        fputs("inside codec callback\n",stderr);fflush(stderr);
        const AVCodec *selected=avcodec_find_encoder_by_name("encode");
        av_assert0(selected && !strcmp(selected->name,"encode"));
        fputs("returned to codec callback\n",stderr);
    }
    switch(kind) {
    case AV_CODEC_CONFIG_PIX_FORMAT: *out=pixels;break;
    case AV_CODEC_CONFIG_SAMPLE_FORMAT: *out=samples;break;
    case AV_CODEC_CONFIG_SAMPLE_RATE: *out=rates;break;
    case AV_CODEC_CONFIG_CHANNEL_LAYOUT: *out=layouts;break;
    default: av_assert0(0);
    }
    *count=1;return codec ? 0 : -1;
}

FFCodec test_first = {.p.name="first",.p.id=AV_CODEC_ID_FLAC,.p.type=AVMEDIA_TYPE_AUDIO,
                      .p.capabilities=AV_CODEC_CAP_EXPERIMENTAL,.is_decoder=1,.get_supported_config=describe};
FFCodec test_second = {.p.name="second",.p.id=AV_CODEC_ID_FLAC,.p.type=AVMEDIA_TYPE_AUDIO,
                       .p.capabilities=AV_CODEC_CAP_EXPERIMENTAL,.is_decoder=1};
FFCodec test_stable = {.p.name="stable",.p.id=AV_CODEC_ID_FLAC,.p.type=AVMEDIA_TYPE_AUDIO,.is_decoder=1};
FFCodec test_encode = {.p.name="encode",.p.id=AV_CODEC_ID_FLAC,.p.type=AVMEDIA_TYPE_AUDIO};
FFCodec test_explicit = {.p.name="pix_known",.p.id=AV_CODEC_ID_RAWVIDEO,.p.type=AVMEDIA_TYPE_VIDEO,.is_decoder=1,
                         .p.pix_fmts=pixels,.get_supported_config=describe};
FFCodec test_computed = {.p.name="pix_missing",.p.id=AV_CODEC_ID_MPEG4,.p.type=AVMEDIA_TYPE_VIDEO,.p.capabilities=AV_CODEC_CAP_EXPERIMENTAL,.is_decoder=1,
                         .get_supported_config=describe};

static pthread_mutex_t gate=PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t condition=PTHREAD_COND_INITIALIZER;
static unsigned started, go;
static void *observe(void *arg)
{
    (void)arg;
    pthread_mutex_lock(&gate);started++;pthread_cond_broadcast(&condition);
    while(!go) pthread_cond_wait(&condition,&gate);
    pthread_mutex_unlock(&gate);
    for(int rep=0;rep<25;rep++){
        void *iter=NULL;const AVCodec *c;unsigned seen=0;
        while((c=av_codec_iterate(&iter))){
            if(c==&test_first.p) av_assert0(c->sample_fmts==samples && c->supported_samplerates==rates && c->ch_layouts==layouts);
            if(c==&test_computed.p) av_assert0(c->pix_fmts==pixels);
            seen++;
        }
        av_assert0(seen==6);
        av_assert0(avcodec_find_encoder(AV_CODEC_ID_FLAC)==&test_encode.p);
        av_assert0(avcodec_find_decoder(AV_CODEC_ID_FLAC)==&test_second.p);
        av_assert0(avcodec_find_decoder_by_name("stable")==&test_stable.p);
        av_assert0(avcodec_find_decoder(AV_CODEC_ID_MPEG4)==&test_computed.p);
    }
    return NULL;
}
int main(int argc,char **argv)
{
    nested=argc>1 && !strcmp(argv[1],"reenter");
    if(argc>1 && !strcmp(argv[1],"single-experimental"))
        test_second.p.capabilities=0;
    pthread_t threads[8];
    for(unsigned i=0;i<8;i++) av_assert0(!pthread_create(&threads[i],NULL,observe,NULL));
    pthread_mutex_lock(&gate);while(started!=8) pthread_cond_wait(&condition,&gate);
    go=1;pthread_cond_broadcast(&condition);pthread_mutex_unlock(&gate);
    for(unsigned i=0;i<8;i++) av_assert0(!pthread_join(threads[i],NULL));
    printf("registrations %u",calls);for(unsigned i=0;i<calls;i++)printf(" %u",events[i]);putchar('\n');
    return calls!=4;
}
