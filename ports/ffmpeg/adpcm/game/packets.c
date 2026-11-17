/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/samplefmt.h"

static const enum AVCodecID ids[] = {
    AV_CODEC_ID_ADPCM_ARGO, AV_CODEC_ID_ADPCM_AGM, AV_CODEC_ID_ADPCM_CIRCUS,
};
static int refuse;

static void number(int64_t value)
{
    uint8_t data[8];
    AV_WL64(data, value);
    fwrite(data, 1, 8, stdout);
}

static int allocate(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    number(frame->nb_samples);
    if (refuse) {
        refuse = 0;
        return AVERROR(ENOMEM);
    }
    return avcodec_default_get_buffer2(ctx, frame, flags);
}

static void record(AVFrame *frame)
{
    int channels = frame->ch_layout.nb_channels;
    int planar = av_sample_fmt_is_planar(frame->format);
    number(frame->nb_samples);
    number(frame->format);
    number(frame->pts);
    for (int n = 0; n < frame->nb_samples; n++) {
        for (int ch = 0; ch < channels; ch++) {
            const int16_t *pcm = (const int16_t *)frame->extended_data[planar ? ch : 0];
            uint8_t pair[2];
            AV_WL16(pair, pcm[planar ? n : n * channels + ch]);
            fwrite(pair, 1, 2, stdout);
        }
    }
}

static int make_packet(AVPacket *pkt, int mode, int channels, int trial)
{
    static const int steps[] = {-32768, -7, -1, 0, 1, 126, 127, 24576, 32767};
    static const int predictors[] = {-32768, 32767, -32767, 7, 0, -1, 30000, -30000, 1};
    uint8_t data[512];
    int seed = trial == 39 ? 0 : trial;
    int size = 113;
    for (int i = 0; i < sizeof(data); i++)
        data[i] = 131 * i + 113 * seed + (i >> 2);
    if (mode == 0) {
        int blocks = 3, stride = 17 * channels;
        size = blocks * stride + seed % stride;
        for (int b = 0; b < blocks * channels; b++) {
            uint8_t *block = data + 17 * b;
            block[0] = 37 * seed + 151 * b;
            if ((seed + b) % 4 == 0) memset(block + 1, 0x77, 16);
            if ((seed + b) % 4 == 1) memset(block + 1, 0x88, 16);
        }
        if (trial == 33) size = stride - 1;
        if (trial == 34) size = stride;
    } else if (mode == 1) {
        for (int ch = 0; ch < channels; ch++) {
            int index = (seed + 5 * ch) % 9;
            AV_WL16(data + 2 * ch, predictors[index]);
            AV_WL16(data + 2 * (ch + channels), steps[index]);
        }
        if (trial == 33) size = 4 * channels;
        if (trial == 34) size = 4 * channels + 1;
    } else {
        for (int i = 0; i < size; i++) {
            unsigned run = (i / channels + seed) % 40;
            if (run < 10) data[i] = 127;
            else if (run < 20) data[i] = 128;
            else if (run < 30) data[i] = 0;
        }
        if (trial == 33) size = 1;
        if (trial == 34) size = channels;
    }
    if (av_new_packet(pkt, size) < 0) return 1;
    memcpy(pkt->data, data, size);
    pkt->pts = trial;
    return 0;
}

static int exercise(int mode, int channels, int bad_setup)
{
    const AVCodec *codec = avcodec_find_decoder(ids[mode]);
    if (!codec) return 1;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    int valid = channels <= 2 && !bad_setup;
    int seen = 0;
    av_channel_layout_default(&ctx->ch_layout, channels);
    ctx->sample_rate = 32000;
    ctx->bits_per_coded_sample = bad_setup == 1 ? 3 : 4;
    ctx->block_align = 17 * channels - (bad_setup == 2);
    ctx->get_buffer2 = allocate;
    int ret = avcodec_open2(ctx, codec, NULL);
    number(mode); number(channels); number(bad_setup); number(ret);
    if ((ret >= 0) != valid) return 2;
    for (int trial = 0; valid && trial < 40; trial++) {
        if (trial == 39) avcodec_flush_buffers(ctx);
        if (make_packet(pkt, mode, channels, trial)) return 3;
        refuse = trial == 35;
        number(trial); number(pkt->size);
        number(avcodec_send_packet(ctx, pkt));
        av_packet_unref(pkt);
        while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
            record(frame);
            if (!held && !(held = av_frame_clone(frame))) return 4;
            seen++;
            av_frame_unref(frame);
        }
        number(ret);
    }
    if (valid) {
        if (seen < 38) return 5;
        number(avcodec_send_packet(ctx, NULL));
        number(avcodec_receive_frame(ctx, frame));
    }
    avcodec_free_context(&ctx);
    av_packet_free(&pkt);
    av_frame_free(&frame);
    if (held) {
        record(held);
        av_frame_free(&held);
    }
    return 0;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (int mode = 0; mode < 3; mode++) {
        for (int channels = 1; channels <= 3; channels++) {
            int ret = exercise(mode, channels, 0);
            if (ret) return ret;
        }
    }
    for (int bad = 1; bad <= 2; bad++) {
        int ret = exercise(0, 2, bad);
        if (ret) return ret;
    }
    return ferror(stdout) != 0;
}
