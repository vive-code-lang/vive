/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/aacenc.h"
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "libavutil/opt.h"

typedef struct SearchCase {
    int channels, rate, bitrate, cutoff, qscale, pns, stereo;
} SearchCase;

static const SearchCase cases[] = {
    { 1, 48000,  48000,     0,   0, 1, 0 },
    { 2, 44100,  64000,     0,   0, 1, 1 },
    { 2, 48000, 192000,  7600,   0, 0, 0 },
    { 2, 32000,  64000,     0, 236, 1, 1 },
    { 6, 48000, 176000, 12300,   0, 1, 1 },
};

static AACCoefficientsEncoder original;
static int scenario, calls;

static void observe(AVCodecContext *avctx, AACEncContext *s, SingleChannelElement *sce, float lambda)
{
    original.search_for_quantizers(avctx, s, sce, lambda);
    unsigned groups = 0;
    for (int w = 0; w < sce->ics.num_windows; w += sce->ics.group_len[w])
        groups |= 1u << (w + sce->ics.group_len[w] - 1);
    uint32_t header[] = { scenario, calls++, s->cur_channel, s->cur_type, sce->ics.num_windows,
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
static void fill(AVFrame *frame, int block)
{
    uint32_t rng = 0x8dc501u + block;
    for (int ch = 0; ch < frame->ch_layout.nb_channels; ch++) {
        float *plane = (float *)frame->extended_data[ch];
        for (int j = 0; j < frame->nb_samples; j++) {
            uint32_t n = block * frame->nb_samples + j;
            rng = rng * 1664525u + 1013904223u;
            int saw = (int)((n * (1137u + 89u * ch)) & 65535) - 32768;
            int noise = (int)(rng >> 16) - 32768;
            int attack = (block == 3 || block == 8) && j < 80;
            int tone = block < 2 ? 0 : saw / 3;
            plane[j] = (tone + (attack ? noise / 2 : block >= 6 ? noise / 7 : 0)) * (1.0f / 32768.0f);
        }
    }
}

static void drain(AVCodecContext *avctx, AVPacket *packet)
{
    int ret;
    while ((ret = avcodec_receive_packet(avctx, packet)) >= 0)
        av_packet_unref(packet);
    av_assert0(ret == AVERROR(EAGAIN) || ret == AVERROR_EOF);
}

int main(void)
{
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_AAC);
    av_log_set_level(AV_LOG_ERROR);
    for (scenario = 0; scenario < FF_ARRAY_ELEMS(cases); scenario++) {
        const SearchCase *c = &cases[scenario];
        AVCodecContext *avctx = avcodec_alloc_context3(codec);
        avctx->sample_fmt = AV_SAMPLE_FMT_FLTP;
        avctx->sample_rate = c->rate;
        avctx->bit_rate = c->bitrate;
        avctx->cutoff = c->cutoff;
        avctx->global_quality = c->qscale;
        if (c->qscale)
            avctx->flags |= AV_CODEC_FLAG_QSCALE;
        av_channel_layout_default(&avctx->ch_layout, c->channels);
        av_assert0(av_opt_set(avctx->priv_data, "aac_coder", "twoloop", 0) >= 0);
        av_assert0(av_opt_set_int(avctx->priv_data, "aac_pns", c->pns, 0) >= 0);
        av_assert0(av_opt_set_int(avctx->priv_data, "aac_is", c->stereo, 0) >= 0);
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
        frame->sample_rate = c->rate;
        frame->nb_samples = avctx->frame_size;
        av_assert0(av_channel_layout_copy(&frame->ch_layout, &avctx->ch_layout) >= 0);
        av_assert0(av_frame_get_buffer(frame, 0) >= 0);
        for (int block = 0; block < 10; block++) {
            av_assert0(av_frame_make_writable(frame) >= 0);
            fill(frame, block);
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
    }
    return ferror(stdout) != 0;
}
