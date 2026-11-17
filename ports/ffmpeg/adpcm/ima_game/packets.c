/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/samplefmt.h"

static int refuse;

static void number(int64_t value)
{
    uint8_t bytes[8];
    AV_WL64(bytes, value);
    fwrite(bytes, 1, sizeof(bytes), stdout);
}

static int get_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    number(frame->nb_samples);
    if (refuse) {
        refuse = 0;
        return AVERROR(ENOMEM);
    }
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret >= 0) {
        int planes = av_sample_fmt_is_planar(frame->format) ? frame->ch_layout.nb_channels : 1;
        for (int ch = 0; ch < planes; ch++)
            memset(frame->extended_data[ch], 0xa5, frame->linesize[0]);
    }
    return ret;
}

static void record(const AVFrame *frame)
{
    int ch = frame->ch_layout.nb_channels;
    int planar = av_sample_fmt_is_planar(frame->format);
    number(frame->nb_samples);
    number(frame->pts);
    number(frame->format);
    for (int i = 0; i < frame->nb_samples; i++) {
        for (int lane = 0; lane < ch; lane++) {
            int16_t *p = (int16_t *)frame->extended_data[planar ? lane : 0];
            uint8_t sample[2];
            AV_WL16(sample, p[planar ? i : i * ch + lane]);
            fwrite(sample, 1, sizeof(sample), stdout);
        }
    }
}

static int make_packet(AVPacket *packet, enum AVCodecID id, int channels, int k)
{
    const int lengths[] = {0, 1, 2, 7, 32, 257, 519, 770, 1, 8, 39, 128, 257, 32, 4, 17};
    int len = lengths[k];
    int header = 0, width = 0, format = k % 4;
    switch (id) {
    case AV_CODEC_ID_ADPCM_IMA_ACORN:
    case AV_CODEC_ID_ADPCM_IMA_MAGIX:
    case AV_CODEC_ID_ADPCM_IMA_PDA:
    case AV_CODEC_ID_ADPCM_IMA_MOFLEX:
        header = 4 * channels;
        break;
    case AV_CODEC_ID_ADPCM_IMA_EA_EACS:
        header = 4 + 8 * channels;
        break;
    case AV_CODEC_ID_ADPCM_IMA_HVQM2:
        width = format == 0 ? 2 : 0;
        header = 6 + width * channels;
        break;
    case AV_CODEC_ID_ADPCM_IMA_HVQM4:
        width = format == 1 ? 2 : format == 3 ? 3 : 0;
        header = 6 + width * channels;
        break;
    default:
        break;
    }
    int size = k == 0 ? 1 : header + len;
    if (av_new_packet(packet, size) < 0)
        return 1;
    uint8_t *p = packet->data;
    for (int j = 0; j < size; j++)
        p[j] = k == 5 ? 0x77 : k == 6 ? 0xff : 29 + 157 * j + 53 * k + (j >> 4);
    packet->pts = 100 + k;
    if (!header || k == 0)
        return 0;
    if (id == AV_CODEC_ID_ADPCM_IMA_HVQM2 || id == AV_CODEC_ID_ADPCM_IMA_HVQM4) {
        AV_WB16(p, format);
        AV_WB16(p + 4, k == 1 ? 0 : k == 4 ? len * 7 : len * 2 - 1);
        for (int lane = 0; lane < channels; lane++) {
            if (width)
                AV_WB16(p + 6 + width * lane, 0x7c37 - 0xc866 * lane + k * 3);
            if (width == 3)
                p[6 + width * lane + 2] = k * 17 + lane * 71;
        }
        return 0;
    }
    if (id == AV_CODEC_ID_ADPCM_IMA_EA_EACS) {
        int count = len * 2 / channels;
        if (k == 8) count++;
        if (k == 9) count--;
        if (k == 13) count = 0;
        AV_WL32(p, count);
        for (int lane = 0; lane < channels; lane++) {
            AV_WL32(p + 4 + lane * 4, k == 3 ? 89 : 0x10000 + (k * 17 + lane * 39) % 89);
            AV_WL32(p + 4 + 4 * (channels + lane), k == 11 ? 65537 : (lane ? 1 : -1) * (50000 - 724 * k));
        }
        return 0;
    }
    for (int lane = 0; lane < channels; lane++) {
        uint16_t predictor = 0xc0cd - 0x7e5c * lane + k * 3;
        uint16_t index = k == 3 ? 89 : (k * 17 + lane * 39) % 89;
        if (id == AV_CODEC_ID_ADPCM_IMA_ACORN || id == AV_CODEC_ID_ADPCM_IMA_PDA)
            index |= 0xcd00;
        int swapped = id == AV_CODEC_ID_ADPCM_IMA_MOFLEX;
        AV_WL16(p + 4 * lane, swapped ? index : predictor);
        AV_WL16(p + 4 * lane + 2, swapped ? predictor : index);
    }
    return 0;
}

static int exercise(enum AVCodecID id, int channels, int variant)
{
    const AVCodec *codec = avcodec_find_decoder(id);
    if (!codec)
        return 1;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    AVPacket *packet = av_packet_alloc();
    ctx->sample_rate = 32000;
    av_channel_layout_default(&ctx->ch_layout, channels);
    ctx->get_buffer2 = get_buffer;
    ctx->extradata_size = 28;
    ctx->extradata = av_mallocz(28 + AV_INPUT_BUFFER_PADDING_SIZE);
    AV_WL32(ctx->extradata, 50000);
    AV_WL32(ctx->extradata + 4, -51000);
    AV_WL32(ctx->extradata + 8, 87);
    AV_WL32(ctx->extradata + 16, 79000);
    AV_WL32(ctx->extradata + 20, 80);
    if (id == AV_CODEC_ID_ADPCM_IMA_WS)
        AV_WL16(ctx->extradata, variant ? 3 : 2);
    ctx->block_align = variant ? 231 : 0;
    number(id); number(channels); number(variant);
    if (avcodec_open2(ctx, codec, NULL) < 0)
        return 2;
    int seen = 0;
    for (int k = 0; k < 16; k++) {
        if (k == 12) avcodec_flush_buffers(ctx);
        if (make_packet(packet, id, channels, k)) return 3;
        refuse = k == 10;
        number(k);
        number(avcodec_send_packet(ctx, packet));
        av_packet_unref(packet);
        int ret;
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
    avcodec_free_context(&ctx);
    av_frame_free(&frame);
    av_packet_free(&packet);
    if (held) {
        record(held);
        av_frame_free(&held);
    }
    return id == AV_CODEC_ID_ADPCM_IMA_MAGIX && channels == 1 ? seen != 0 : seen < 3;
}

int main(int argc, char **argv)
{
    const enum AVCodecID ids[] = {
        AV_CODEC_ID_ADPCM_IMA_ACORN, AV_CODEC_ID_ADPCM_IMA_APC, AV_CODEC_ID_ADPCM_IMA_APM,
        AV_CODEC_ID_ADPCM_IMA_CUNNING, AV_CODEC_ID_ADPCM_IMA_EA_EACS, AV_CODEC_ID_ADPCM_IMA_EA_SEAD,
        AV_CODEC_ID_ADPCM_IMA_ESCAPE, AV_CODEC_ID_ADPCM_IMA_MAGIX, AV_CODEC_ID_ADPCM_IMA_MOFLEX,
        AV_CODEC_ID_ADPCM_IMA_MTF, AV_CODEC_ID_ADPCM_IMA_OKI, AV_CODEC_ID_ADPCM_IMA_PDA,
        AV_CODEC_ID_ADPCM_IMA_SSI, AV_CODEC_ID_ADPCM_IMA_ALP, AV_CODEC_ID_ADPCM_IMA_WS,
        AV_CODEC_ID_ADPCM_IMA_HVQM2, AV_CODEC_ID_ADPCM_IMA_HVQM4,
    };
    for (int i = 0; i < sizeof(ids) / sizeof(*ids); i++) {
        if (argc > 1 && strcmp(argv[1], avcodec_get_name(ids[i]))) continue;
        for (int ch = 1; ch <= 2; ch++)
            for (int variant = 0; variant <= 1; variant++) {
                int ret = exercise(ids[i], ch, variant);
                if (ret) return ret;
            }
    }
    return ferror(stdout) != 0;
}
