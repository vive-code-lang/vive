/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_desc.h"
#include "libavutil/avassert.h"

static const char *name(const AVCodec *c) { return c ? c->name : "<none>"; }
int main(int argc,char **argv)
{
    void *iter=NULL;const AVCodec *codec;unsigned n=0;
    if(argc>1 && !strcmp(argv[1],"past-end")) { iter=(void *)(uintptr_t)UINT_MAX;return !!av_codec_iterate(&iter); }
    while((codec=av_codec_iterate(&iter))){
        printf("codec %u %s %d %d %d %d\n",n,codec->name,codec->id,codec->type,av_codec_is_encoder(codec),av_codec_is_decoder(codec));
        av_assert0((uintptr_t)iter==++n);
        printf(" id %s %s name %s %s\n",name(avcodec_find_encoder(codec->id)),name(avcodec_find_decoder(codec->id)),
               name(avcodec_find_encoder_by_name(codec->name)),name(avcodec_find_decoder_by_name(codec->name)));
        if(codec->pix_fmts) {
            printf(" pix");
            for(const enum AVPixelFormat *f=codec->pix_fmts;*f!=AV_PIX_FMT_NONE;f++) printf(" %d",*f);
            putchar('\n');
        }
        if(codec->sample_fmts) {
            printf(" sample");
            for(const enum AVSampleFormat *f=codec->sample_fmts;*f!=AV_SAMPLE_FMT_NONE;f++) printf(" %d",*f);
            putchar('\n');
        }
        if(codec->supported_samplerates) {
            printf(" rate");
            for(const int *f=codec->supported_samplerates;*f;f++) printf(" %d",*f);
            putchar('\n');
        }
        if(codec->ch_layouts) {
            printf(" layout");
            for(const AVChannelLayout *l=codec->ch_layouts;l->nb_channels;l++){char description[90];av_channel_layout_describe(l,description,sizeof(description));printf(" %s",description);}
            putchar('\n');
        }
    }
    av_assert0(!av_codec_iterate(&iter) && (uintptr_t)iter==n);
    const AVCodecDescriptor *desc=NULL;unsigned descriptors=0;
    while((desc=avcodec_descriptor_next(desc))){
        const AVCodec *e=avcodec_find_encoder(desc->id),*d=avcodec_find_decoder(desc->id);
        const AVCodec *en=avcodec_find_encoder_by_name(desc->name),*dn=avcodec_find_decoder_by_name(desc->name);
        printf("descriptor %d %s %s %s %s\n",desc->id,name(e),name(d),name(en),name(dn));descriptors++;
    }
    av_assert0(!avcodec_find_decoder_by_name(NULL) && !avcodec_find_encoder_by_name(NULL));
    av_assert0(!avcodec_find_decoder_by_name("x-missing") && !avcodec_find_encoder_by_name(""));
    printf("counts %u %u\n",n,descriptors);
    return 0;
}
