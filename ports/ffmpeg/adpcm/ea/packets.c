/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/samplefmt.h"

static const enum AVCodecID codecs[] = {
    AV_CODEC_ID_ADPCM_EA, AV_CODEC_ID_ADPCM_EA_MAXIS_XA, AV_CODEC_ID_ADPCM_EA_R1,
    AV_CODEC_ID_ADPCM_EA_R2, AV_CODEC_ID_ADPCM_EA_R3, AV_CODEC_ID_ADPCM_EA_XAS,
};
static int refuse;

static void number(int64_t value)
{
    uint8_t bytes[8];
    AV_WL64(bytes, value);
    fwrite(bytes, 1, 8, stdout);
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

static void record(const AVFrame *frame)
{
    int channels = frame->ch_layout.nb_channels;
    int planar = av_sample_fmt_is_planar(frame->format);
    number(frame->format);
    number(frame->nb_samples);
    number(frame->pts);
    for (int i = 0; i < frame->nb_samples; i++) {
        for (int lane = 0; lane < channels; lane++) {
            const int16_t *pcm = (const int16_t *)frame->extended_data[planar ? lane : 0];
            uint8_t pair[2];
            AV_WL16(pair, pcm[planar ? i : i * channels + lane]);
            fwrite(pair, 1, sizeof(pair), stdout);
        }
    }
}

static void put_word(uint8_t *at, uint32_t value, int big)
{
    if (big) AV_WB32(at, value);
    else AV_WL32(at, value);
}

static int packet(AVPacket *pkt, int mode, int channels, int trial)
{
    uint8_t bytes[2048];
    int size = 0, blocks = 2;
    int pattern = trial == 12 ? 0 : trial;
    for (int i = 0; i < sizeof(bytes); i++)
        bytes[i] = 193 * i + 31 * pattern + 127;
    if (mode == 0) {
        size = 12 + blocks * 15 * channels;
        AV_WL32(bytes, blocks * 28 + 3);
        if (trial % 2) size += channels == 1 ? 3 : 2;
        if (trial == 4) AV_WL32(bytes, 28);
        if (trial == 5) AV_WL32(bytes, UINT32_MAX);
        if (trial == 6) size--;
        if (trial == 7) size = 4;
    } else if (mode == 1) {
        size = channels * 33 + trial % channels;
        if (trial == 5) size = channels;
        if (trial == 6) size = channels * 2;
        if (trial == 7) size = 1;
    } else if (mode < 5) {
        int stride = 15 + 61 + (mode == 2 ? 4 : 0);
        int base = 4 + channels * 4;
        size = base + channels * stride;
        put_word(bytes, blocks * 28 + 17, mode == 4);
        for (int lane = 0; lane < channels; lane++) {
            int cursor = base + lane * stride + (mode == 2 ? 4 : 0);
            uint32_t offset = lane * stride;
            int raw_first = (trial + lane) % 2;
            bytes[cursor] = raw_first ? 0xee : 0x24;
            bytes[cursor + (raw_first ? 61 : 15)] = raw_first ? 0x3c : 0xee;
            if (trial == 3 && lane == 0) offset = size + 200;
            if (trial == 4) offset = 0x80000000u;
            if (trial == 5) offset = UINT32_MAX;
            if (trial == 6) {
                offset = size - base - 2;
                bytes[size - 2] = 0xee;
            }
            put_word(bytes + 4 + 4 * lane, offset, mode == 4);
        }
        if (trial == 7) size = base;
        if (trial == 8) put_word(bytes, 0x80000001u, mode == 4);
    } else {
        size = 76 * channels;
        if (trial == 4) size *= 2;
        if (trial == 5) size--;
        if (trial == 6) size += 1;
        if (trial == 7) size = 1;
    }
    if (av_new_packet(pkt, size) < 0) return 1;
    memcpy(pkt->data, bytes, size);
    pkt->pts = 100 + trial;
    return 0;
}

static int exercise(int mode, int channels)
{
    const AVCodec *codec = avcodec_find_decoder(codecs[mode]);
    if (!codec) return 1;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    AVPacket *pkt = av_packet_alloc();
    int ret, seen = 0;
    av_channel_layout_default(&ctx->ch_layout, channels);
    ctx->sample_rate = 32000;
    ctx->get_buffer2 = allocate;
    ret = avcodec_open2(ctx, codec, NULL);
    number(mode); number(channels); number(ret);
    if ((ret >= 0) != (channels <= (mode < 2 ? 2 : 6))) return 2;
    if (ret >= 0) {
        for (int trial = 0; trial <= 12; trial++) {
            if (trial == 12) avcodec_flush_buffers(ctx);
            if (packet(pkt, mode, channels, trial)) return 3;
            refuse = trial == 9;
            ret = avcodec_send_packet(ctx, pkt);
            number(trial); number(ret);
            av_packet_unref(pkt);
            while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
                record(frame);
                if (!held && !(held = av_frame_clone(frame))) return 4;
                seen++;
                av_frame_unref(frame);
            }
            number(ret);
        }
        number(avcodec_send_packet(ctx, NULL));
        number(avcodec_receive_frame(ctx, frame));
        if (seen < 5) return 5;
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
    for (unsigned mode = 0; mode < sizeof(codecs)/sizeof(*codecs); mode++)
        for (int channels = 1; channels <= (mode < 2 ? 3 : 7); channels++) {
            int ret = exercise(mode, channels);
            if (ret) return ret;
        }
    return ferror(stdout) != 0;
}
