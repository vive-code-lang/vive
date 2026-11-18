/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/aacenc.h"
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "libavutil/opt.h"

static AACCoefficientsEncoder original;
static int calls;

static void observe(AVCodecContext *avctx, AACEncContext *s, SingleChannelElement *sce, float lambda)
{
    original.search_for_quantizers(avctx, s, sce, lambda);
    unsigned groups = 0;
    for (int w = 0; w < sce->ics.num_windows; w += sce->ics.group_len[w])
        groups |= 1u << (w + sce->ics.group_len[w] - 1);
    ++calls;
    uint32_t header[] = { s->cur_channel, s->cur_type, sce->ics.num_windows,
                          groups, sce->ics.num_swb, av_float2int(lambda), s->psy.cutoff,
                          s->quantize_band_cost_cache_generation };
    uint8_t books[128];
    for (int i = 0; i < 128; i++)
        books[i] = sce->band_type[i];
    fwrite(header, sizeof(header), 1, stdout);
    fwrite(sce->zeroes, 1, 128, stdout);
    fwrite(books, 1, 128, stdout);
    fwrite(sce->sf_idx, sizeof(sce->sf_idx), 1, stdout);
}

/* A quiet lead-in, two abrupt attacks, and correlated and independent
 * channel content exercise band removal, short windows and rate control. */
static void samples(int channels, int block)
{
    uint32_t rng = 0x8dc501u + block;
    for (int ch = 0; ch < channels; ch++) {
        for (int j = 0; j < 1024; j++) {
            uint32_t n = block * 1024 + j;
            rng = rng * 1664525u + 1013904223u;
            int saw = (int)((n * (1137u + 89u * ch)) & 65535) - 32768;
            int noise = (int)(rng >> 16) - 32768;
            int attack = (block == 3 || block == 8) && j < 80;
            int tone = block < 2 ? 0 : saw / 3;
            uint16_t pcm = tone + (attack ? noise / 2 : block >= 6 ? noise / 7 : 0);
            putchar(pcm & 0xff);
            putchar(pcm >> 8);
        }
    }
}

static int read_frame(AVFrame *frame)
{
    for (int ch = 0; ch < frame->ch_layout.nb_channels; ++ch) {
        float *plane = (float *)frame->extended_data[ch];
        for (int j = 0; j < frame->nb_samples; ++j) {
            int lo = getchar();
            if (lo == EOF && !ch && !j && !ferror(stdin))
                return 0;
            int hi = getchar();
            av_assert0(hi != EOF);
            plane[j] = (int16_t)(hi << 8 | lo) * (1.0f / 32768.0f);
        }
    }
    return 1;
}

static void drain(AVCodecContext *avctx, AVPacket *packet)
{
    int ret;
    while ((ret = avcodec_receive_packet(avctx, packet)) >= 0)
        av_packet_unref(packet);
    av_assert0(ret == AVERROR(EAGAIN) || ret == AVERROR_EOF);
}

int main(int argc, char **argv)
{
    if (argc == 3 && !strcmp(argv[1], "--samples")) {
        for (int block = 0; block < 10; ++block)
            samples(atoi(argv[2]), block);
        return ferror(stdout) != 0;
    }
    if (argc != 8)
        return 2;
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_AAC);
    av_log_set_level(AV_LOG_ERROR);
    AVCodecContext *avctx = avcodec_alloc_context3(codec);
    avctx->sample_fmt = AV_SAMPLE_FMT_FLTP;
    avctx->sample_rate = atoi(argv[2]);
    avctx->bit_rate = atoi(argv[3]);
    avctx->cutoff = atoi(argv[4]);
    avctx->global_quality = atoi(argv[5]);
    if (avctx->global_quality)
        avctx->flags |= AV_CODEC_FLAG_QSCALE;
    av_channel_layout_default(&avctx->ch_layout, atoi(argv[1]));
    av_assert0(av_opt_set(avctx->priv_data, "aac_coder", "twoloop", 0) >= 0);
    av_assert0(av_opt_set_int(avctx->priv_data, "aac_pns", atoi(argv[6]), 0) >= 0);
    av_assert0(av_opt_set_int(avctx->priv_data, "aac_is", atoi(argv[7]), 0) >= 0);
    av_assert0(avcodec_open2(avctx, codec, NULL) >= 0);

    AACEncContext *s = avctx->priv_data;
    const AACCoefficientsEncoder *selected = s->coder;
    AACCoefficientsEncoder hooks = original = *selected;
    hooks.search_for_quantizers = observe;
    s->coder = &hooks;
    calls = 0;

    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    frame->format = avctx->sample_fmt;
    frame->sample_rate = avctx->sample_rate;
    frame->nb_samples = avctx->frame_size;
    av_assert0(av_channel_layout_copy(&frame->ch_layout, &avctx->ch_layout) >= 0);
    av_assert0(av_frame_get_buffer(frame, 0) >= 0);
    for (int block = 0; ; block++) {
        av_assert0(av_frame_make_writable(frame) >= 0);
        if (!read_frame(frame))
            break;
        frame->pts = block * frame->nb_samples;
        av_assert0(avcodec_send_frame(avctx, frame) >= 0);
        drain(avctx, packet);
    }
    av_assert0(avcodec_send_frame(avctx, NULL) >= 0);
    drain(avctx, packet);
    av_assert0(calls);
    s->coder = selected;
    av_frame_free(&frame);
    av_packet_free(&packet);
    avcodec_free_context(&avctx);
    return ferror(stdout) != 0;
}
