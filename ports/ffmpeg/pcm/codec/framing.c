/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"

int main(int argc, char **argv)
{
    if (argc!=3) return 2;
    const AVCodec *codec=avcodec_find_decoder_by_name(argv[1]);
    int ch=atoi(argv[2]), size=av_get_bits_per_sample(codec->id)/8, align=size*ch;
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    AVFrame *f=av_frame_alloc(); AVPacket *p=av_packet_alloc();
    if (!ctx || !f || !p) return 2;
    av_channel_layout_default(&ctx->ch_layout,ch);
    ctx->sample_rate=44100; ctx->thread_count=1;
    av_log_set_level(AV_LOG_QUIET);
    if (avcodec_open2(ctx,codec,NULL)<0) return 2;
    const int lengths[]={1,align,align+1,5*align-1,257*align+1};
    for (unsigned i=0;i<sizeof(lengths)/sizeof(*lengths);i++) {
        int n=lengths[i];
        if (av_new_packet(p,n)<0) return 2;
        for (int j=0;j<n;j++) p->data[j]=(11+j*97+i)&255;
        int got=0, ret=ffcodec(codec)->cb.decode(ctx,f,&got,p);
        printf("%d %d %d %d\n",n,ret,got,f->nb_samples);
        if (ret>=0) {
            if (ret!=n-n%align || !got || f->nb_samples!=n/align) return 1;
        } else if (n>=align || got || ret!=AVERROR_INVALIDDATA) return 1;
        av_packet_unref(p); av_frame_unref(f);
    }
    avcodec_free_context(&ctx);av_frame_free(&f);av_packet_free(&p);
    return 0;
}
