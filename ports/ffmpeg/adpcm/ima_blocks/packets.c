/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/common.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/samplefmt.h"

static int refuse, refused;

static int get_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (refuse) {
        refuse = 0;
        refused++;
        return AVERROR(ENOMEM);
    }
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret >= 0) {
        int planar = av_sample_fmt_is_planar(frame->format);
        for (int i = 0; i < (planar ? frame->ch_layout.nb_channels : 1); i++)
            memset(frame->extended_data[i], 0xa5, frame->linesize[0]);
    }
    return ret;
}

static void number(int64_t value)
{
    uint8_t bytes[8];
    AV_WL64(bytes, value);
    fwrite(bytes, 1, sizeof(bytes), stdout);
}

static void log_message(void *ctx, int level, const char *fmt, va_list args)
{
    if (level > AV_LOG_WARNING)
        return;
    number(level);
    vfprintf(stdout, fmt, args);
    fputc(0, stdout);
}

static void record(AVFrame *frame)
{
    int channels = frame->ch_layout.nb_channels;
    int planar = av_sample_fmt_is_planar(frame->format);
    number(frame->pts);
    number(frame->nb_samples);
    number(frame->format);
    number(channels);
    for (int i = 0; i < frame->nb_samples; i++)
        for (int ch = 0; ch < channels; ch++) {
            int16_t *pcm = (int16_t *)frame->extended_data[planar ? ch : 0];
            uint8_t bytes[2];
            AV_WL16(bytes, pcm[planar ? i : i * channels + ch]);
            fwrite(bytes, 1, sizeof(bytes), stdout);
        }
}

static int packet_size(enum AVCodecID id, int ch, int bps)
{
    static const int groups[] = {4, 12, 4, 20};
    switch (id) {
    case AV_CODEC_ID_ADPCM_IMA_QT:  return 34 * ch;
    case AV_CODEC_ID_ADPCM_IMA_DK3: return 16 + 39;
    case AV_CODEC_ID_ADPCM_IMA_WAV:
    case AV_CODEC_ID_ADPCM_IMA_XBOX: return (4 + 4 * groups[bps - 2]) * ch;
    case AV_CODEC_ID_ADPCM_IMA_AMV: return 8 + 49;
    default: return (4 + 33) * ch;
    }
}

static void fill(uint8_t *p, int n, enum AVCodecID id, int ch, int k)
{
    for (int i = 0; i < n; i++)
        p[i] = k == 3 ? 0x77 : k == 4 ? 0xff : 19 + 157 * i + 47 * k;
    if (id == AV_CODEC_ID_ADPCM_IMA_DK3) {
        if (n < 16) return;
        AV_WL16(p + 10, k & 1 ? 0x8041 : 0x7f81);
        AV_WL16(p + 12, k & 1 ? 0x7fe2 : 0x8055);
        p[14] = k == 3 ? 88 : 7;
        p[15] = k == 6 ? 89 : 83;
        return;
    }
    if (id == AV_CODEC_ID_ADPCM_IMA_AMV) {
        if (n < 8) return;
        AV_WL16(p, k & 1 ? 0x8000 : 0x7fff);
        p[2] = k == 6 ? 90 : (k * 17) % 89;
        p[3] = 0xa5;
        AV_WL32(p + 4, (n - 8) * 2 - (k & 1) + (k == 11 ? 9 : 0));
        return;
    }
    for (int c = 0; c < ch; c++) {
        int pred = (k & 1 ? 0x8001 : 0x7ffe) + 193 * c;
        int step = k == 6 && c == ch - 1 ? 97 : (k * 23 + c * 13) % 89;
        int at = 4 * c;
        if (id == AV_CODEC_ID_ADPCM_IMA_QT) {
            at = 34 * c;
            if (at + 2 > n) return;
            if (k == 0 || k == 1 || k == 7 || k == 10) {
                AV_WB16(p + at, 0x1000 + c * 128);
                int bytes = FFMIN(n - at - 2, 32);
                memset(p + at + 2, 0, bytes);
                if (bytes) p[at + 2] = k == 0 ? 1 : 0;
            } else {
                AV_WB16(p + at, (pred & 0xff80) | step);
            }
        } else if (id == AV_CODEC_ID_ADPCM_4XM) {
            if (4 * ch > n) return;
            AV_WL16(p + 2 * c, pred);
            AV_WL16(p + 2 * (ch + c), step);
        } else if (id != AV_CODEC_ID_ADPCM_IMA_DAT4) {
            if (at + 4 > n) return;
            if (id == AV_CODEC_ID_ADPCM_IMA_SMJPEG) {
                AV_WB16(p + at, pred);
                p[at + 2] = step;
                p[at + 3] = 0xe5;
            } else if (id == AV_CODEC_ID_ADPCM_IMA_RAD) {
                AV_WL16(p + at, step);
                AV_WL16(p + at + 2, pred);
            } else {
                AV_WL16(p + at, pred);
                AV_WL16(p + at + 2, step);
                if (id == AV_CODEC_ID_ADPCM_IMA_WAV) p[at + 3] = 0xa7;
            }
        }
    }
}

int main(int argc, char **argv)
{
    if (argc != 5) return 1;
    av_log_set_level(AV_LOG_WARNING);
    av_log_set_callback(log_message);
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    if (!codec) return 2;
    int ch = atoi(argv[2]), bps = atoi(argv[3]), align = atoi(argv[4]);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    AVPacket *pkt = av_packet_alloc();
    av_channel_layout_default(&ctx->ch_layout, ch);
    ctx->sample_rate = 32000;
    ctx->bits_per_coded_sample = bps;
    ctx->block_align = align;
    ctx->get_buffer2 = get_buffer;
    int ret = avcodec_open2(ctx, codec, NULL);
    number(ret);
    if (ret < 0) return 3;
    int normal = packet_size(codec->id, ch, bps);
    int head = codec->id == AV_CODEC_ID_ADPCM_IMA_QT ? 34 * ch :
               codec->id == AV_CODEC_ID_ADPCM_IMA_DK3 ? 16 :
               codec->id == AV_CODEC_ID_ADPCM_IMA_AMV ? 8 : ch * 4;
    const int sizes[] = {normal, normal, normal - 1, normal, normal, head, normal,
                         normal, normal, head - 1, normal, normal + 1, 2 * normal,
                         normal + 3, head + 1, normal + ch / 2};
    int frames = 0;
    for (int k = 0; k < sizeof(sizes) / sizeof(*sizes); k++) {
        if (k == 10) avcodec_flush_buffers(ctx);
        if (av_new_packet(pkt, sizes[k]) < 0) return 4;
        fill(pkt->data, sizes[k], codec->id, ch, k);
        if (k == 12) {
            fill(pkt->data, normal, codec->id, ch, 2);
            fill(pkt->data + normal, normal, codec->id, ch, 3);
        }
        pkt->pts = 100 + 31 * k;
        refuse = k == 8;
        ret = avcodec_send_packet(ctx, pkt);
        av_packet_unref(pkt);
        number(k);
        number(ret);
        while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
            number(ret);
            record(frame);
            if (!held && !(held = av_frame_clone(frame))) return 5;
            av_frame_unref(frame);
            frames++;
        }
        number(ret);
    }
    number(avcodec_send_packet(ctx, NULL));
    number(avcodec_receive_frame(ctx, frame));
    avcodec_free_context(&ctx);
    if (held) record(held);
    av_frame_free(&held);
    av_frame_free(&frame);
    av_packet_free(&pkt);
    number(frames);
    number(refused);
    return ferror(stdout) || frames < 5 || refused != 1;
}
