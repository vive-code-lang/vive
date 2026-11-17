/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/samplefmt.h"

static int refuse;

static int buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (refuse) {
        refuse = 0;
        return AVERROR(ENOMEM);
    }
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret == 0) {
        int planes = av_sample_fmt_is_planar(frame->format) ? frame->ch_layout.nb_channels : 1;
        for (int i = 0; i < planes; i++)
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

static void record(AVFrame *frame)
{
    int channels = frame->ch_layout.nb_channels;
    int planes = av_sample_fmt_is_planar(frame->format) ? channels : 1;
    number(frame->nb_samples);
    number(frame->format);
    number(frame->pts);
    for (int plane = 0; plane < planes; plane++) {
        int16_t *samples = (int16_t *)frame->extended_data[plane];
        for (int i = 0; i < frame->nb_samples * channels / planes; i++) {
            uint8_t bytes[2];
            AV_WL16(bytes, samples[i]);
            fwrite(bytes, 1, 2, stdout);
        }
    }
}

static int exercise(const AVCodec *codec, int channels, int align, int depth)
{
    const int ms = codec->id == AV_CODEC_ID_ADPCM_MS;
    const int swf = codec->id == AV_CODEC_ID_ADPCM_SWF;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    AVPacket *pkt = av_packet_alloc();
    ctx->sample_rate = 22050;
    ctx->bits_per_coded_sample = depth;
    ctx->block_align = align;
    ctx->get_buffer2 = buffer;
    av_channel_layout_default(&ctx->ch_layout, channels);
    int ret = avcodec_open2(ctx, codec, NULL);
    number(codec->id); number(channels); number(align); number(depth); number(ret);
    int valid = channels >= 1 && channels <= (ms ? 6 : 2) &&
                (codec->id != AV_CODEC_ID_ADPCM_ZORK || depth == 8);
    if ((ret >= 0) != valid) return 1;
    int seen = 0;
    if (valid) {
        const int sizes[] = {1, 2, 3, channels * 6 + 1, channels * 7 - 1,
                             channels * 7, channels * 7 + 1, 129, 256, 257, 343, 41, 512,
                             17, 64, 255, 1024, 49, 63, 65, 37, 317, 213, 102};
        for (int k = 0; k < (int)(sizeof(sizes) / sizeof(*sizes)); k++) {
            int size = sizes[k];
            int bits = 2 + (k % 4);
            if (swf && k >= 12 && k < 20) {
                int full = channels * (22 + 4095 * bits);
                size = (2 + full + channels * 22 + 7) / 8 + (k < 16 ? -1 : 11);
            }
            if (k == 10 || k == 19) avcodec_flush_buffers(ctx);
            if (av_new_packet(pkt, size) < 0) return 2;
            for (int j = 0; j < size; j++)
                pkt->data[j] = k == 9 ? 0x88 : k == 12 ? 0x77 : j * 67 + k * 29 + j / 17;
            if (swf) pkt->data[0] = ((bits - 2) << 6) | (pkt->data[0] & 63);
            if (ms) {
                int block = align > 0 && align < size ? align : size;
                int samples = (block - 6 * channels) * 2 / channels;
                for (int ch = 0; ch < channels; ch++) {
                    int at = channels > 2 ? ch * (7 + (samples > 2 ? (samples - 2) / 2 : 0)) : ch;
                    if (at < size)
                        pkt->data[at] = k == 17 && ch == channels - 1 ? 255 : (k + ch) % 7;
                }
            }
            pkt->pts = k + 900;
            refuse = k == 13;
            number(k); number(size); number(avcodec_send_packet(ctx, pkt));
            av_packet_unref(pkt);
            while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
                number(ret);
                record(frame);
                seen++;
                if (!held && !(held = av_frame_clone(frame))) return 3;
                av_frame_unref(frame);
            }
            number(ret);
            refuse = 0;
        }
        number(avcodec_send_packet(ctx, NULL)); number(avcodec_receive_frame(ctx, frame));
    }
    av_frame_free(&frame);
    av_packet_free(&pkt);
    avcodec_free_context(&ctx);
    if (held) {
        record(held);
        av_frame_free(&held);
    }
    return valid && !seen;
}

int main(int argc, char **argv)
{
    const char *names[] = {"adpcm_ms", "adpcm_ct", "adpcm_sbpro_2", "adpcm_sbpro_3",
                           "adpcm_sbpro_4", "adpcm_swf", "adpcm_zork"};
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned k = 0; k < sizeof(names) / sizeof(*names); k++) {
        if (argc > 1 && strcmp(argv[1], names[k])) continue;
        const AVCodec *codec = avcodec_find_decoder_by_name(names[k]);
        if (!codec) return 4;
        for (int ch = 0; ch <= (k == 0 ? 7 : 3); ch++) {
            if (argc > 2 && atoi(argv[2]) != ch) continue;
            int ret = exercise(codec, ch, 0, k == 6 ? 8 : 4);
            if (!ret && k == 0) ret = exercise(codec, ch, 43, 4);
            if (!ret && k == 6) ret = exercise(codec, ch, 0, 4);
            if (ret) return ret;
        }
    }
    return ferror(stdout) != 0;
}
