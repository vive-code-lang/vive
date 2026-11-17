/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavutil/avassert.h"
#include "libavutil/error.h"

static const int marker = 401;

static void values(enum AVCodecConfig kind, const void *list, int count)
{
    for (int i = 0; i <= count; i++) {
        switch (kind) {
        case AV_CODEC_CONFIG_PIX_FORMAT:    printf(" %d", ((const enum AVPixelFormat *)list)[i]); break;
        case AV_CODEC_CONFIG_FRAME_RATE: {
            AVRational q = ((const AVRational *)list)[i];
            printf(" %d/%d", q.num, q.den); break;
        }
        case AV_CODEC_CONFIG_SAMPLE_RATE:   printf(" %d", ((const int *)list)[i]); break;
        case AV_CODEC_CONFIG_SAMPLE_FORMAT: printf(" %d", ((const enum AVSampleFormat *)list)[i]); break;
        case AV_CODEC_CONFIG_CHANNEL_LAYOUT: {
            char buffer[128];
            const AVChannelLayout *l = &((const AVChannelLayout *)list)[i];
            if (!l->nb_channels) printf(" %d", l->nb_channels);
            else {
                av_assert0(av_channel_layout_describe(l, buffer, sizeof(buffer)) >= 0);
                printf(" %s", buffer);
            }
            break;
        }
        case AV_CODEC_CONFIG_COLOR_RANGE: printf(" %d", ((const enum AVColorRange *)list)[i]); break;
        case AV_CODEC_CONFIG_ALPHA_MODE:  printf(" %d", ((const enum AVAlphaMode *)list)[i]); break;
        default: break;
        }
    }
}

static void query(const AVCodecContext *ctx, const AVCodec *codec, int kind, int use_default, int omit)
{
    const void *list = &marker;
    int count = -19, status;
    if (use_default)
        status = ff_default_get_supported_config(ctx, codec, kind, 0, &list, &count);
    else
        status = avcodec_get_supported_config(ctx, codec, kind, 0, &list, omit ? NULL : &count);
    printf("config %d %d %d %d %d %d %d", kind, use_default, omit, status, !!list, list == &marker, count);
    if (status == 0 && list && list != &marker && !omit)
        values(kind, list, count);
    putchar('\n');
}

static const AVCodec *callback_codec;
static int callback(const AVCodecContext *ctx, const AVCodec *codec, enum AVCodecConfig kind,
                    unsigned flags, const void **out, int *count)
{
    av_assert0(codec == callback_codec && count);
    printf("callback %d %u %d %d\n", kind, flags, !!ctx, ctx ? ctx->strict_std_compliance : 0);
    *count = 41; *out = &marker;
    return 37;
}

static int unbound(void)
{
    AVCodecContext *ctx = avcodec_alloc_context3(NULL);
    const void *out = &marker; int count = -7;
    int rc = avcodec_get_supported_config(ctx, NULL, AV_CODEC_CONFIG_FRAME_RATE, 0, &out, &count);
    avcodec_free_context(&ctx);
    printf("unbound %d %d %d\n", rc, count, out == &marker);
    return rc == AVERROR(EINVAL) && count == -7 && out == &marker ? 0 : 1;
}

int main(int argc, char **argv)
{
    static const enum AVPixelFormat pixels[] = { AV_PIX_FMT_GRAY8, AV_PIX_FMT_YUV420P, AV_PIX_FMT_NONE, AV_PIX_FMT_BGR24 };
    static const AVRational fps[] = { {30000,1001}, {1,0}, {0,99}, {7,3} };
    static const int rates[] = { 44100, 48000, 0, 11 };
    static const enum AVSampleFormat samples[] = { AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_NONE, AV_SAMPLE_FMT_S16 };
    static const AVChannelLayout layouts[] = { AV_CHANNEL_LAYOUT_STEREO, AV_CHANNEL_LAYOUT_5POINT1, {0} };
    const AVCodec *codec; void *iter = NULL;
    if (argc > 1 && !strcmp(argv[1], "unbound")) return unbound();
    while ((codec = av_codec_iterate(&iter))) {
        AVCodecContext *ctx = avcodec_alloc_context3(codec);
        av_assert0(ctx);
        printf("codec %s\n", codec->name);
        for (int k=-1; k<=AV_CODEC_CONFIG_ALPHA_MODE+1; k++) {
            query(ctx, codec, k, 1, 0);
            query(ctx, NULL, k, 0, 0);
            query(NULL, codec, k, 0, 1);
        }
        avcodec_free_context(&ctx);
    }
    for (int media = AVMEDIA_TYPE_UNKNOWN; media < AVMEDIA_TYPE_NB; media++)
        for (unsigned bits=0; bits<4; bits++)
            for (int empty=0; empty<=1; empty++) {
                FFCodec c = { .p.type=media, .color_ranges=bits, .alpha_modes=3-bits };
                if (!empty) {
                    c.p.pix_fmts=pixels; c.p.supported_framerates=fps; c.p.supported_samplerates=rates;
                    c.p.sample_fmts=samples; c.p.ch_layouts=layouts;
                }
                printf("synthetic %d %u %d\n", media, bits, empty);
                for (int k=-1; k<=AV_CODEC_CONFIG_ALPHA_MODE+1; k++)
                    query(NULL, &c.p, k, 0, 0);
            }
    FFCodec f = { .p.name="custom", .p.type=AVMEDIA_TYPE_VIDEO, .get_supported_config=callback };
    AVCodecContext ctx = { .codec=&f.p, .strict_std_compliance=15 };
    callback_codec=&f.p;
    const void *out=NULL; int count=0;
    int a=avcodec_get_supported_config(&ctx, NULL, (enum AVCodecConfig)19, 0x8123, &out, &count);
    int b=avcodec_get_supported_config(NULL, &f.p, (enum AVCodecConfig)23, 0xabcd, &out, NULL);
    printf("custom %d %d %d %d\n", a, b, count, out==&marker);
    return 0;
}
