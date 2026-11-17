/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Emit the public API's return values, metadata and payloads for both builds. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"

static int refuse_frame, refuse_packet;

static void number(int64_t value)
{
    uint8_t buf[8];
    AV_WL64(buf, value);
    fwrite(buf, 1, sizeof(buf), stdout);
}

static int status(int ret)
{
    number(ret);
    return ret;
}

static int drain_decoder(AVCodecContext *ctx, AVFrame *frame)
{
    return status(avcodec_send_packet(ctx, NULL)) == 0 &&
           status(avcodec_receive_frame(ctx, frame)) == AVERROR_EOF;
}

static int allocate_frame(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (refuse_frame) {
        refuse_frame = 0;
        return AVERROR(ENOMEM);
    }
    return avcodec_default_get_buffer2(ctx, frame, flags);
}

static int allocate_packet(AVCodecContext *ctx, AVPacket *pkt, int flags)
{
    if (refuse_packet) {
        refuse_packet = 0;
        return AVERROR(ENOMEM);
    }
    return avcodec_default_get_encode_buffer(ctx, pkt, flags);
}

static void record_frame(const AVFrame *frame)
{
    const int16_t *pcm = (const int16_t *)frame->data[0];
    number(frame->nb_samples); number(frame->format); number(frame->sample_rate);
    number(frame->ch_layout.nb_channels); number(frame->pts); number(frame->duration);
    for (int n = 0; n < frame->nb_samples; n++) {
        uint8_t bytes[2];
        AV_WL16(bytes, pcm[n]);
        fwrite(bytes, 1, sizeof(bytes), stdout);
    }
}

static void record_packet(const AVPacket *pkt)
{
    number(pkt->size); number(pkt->pts); number(pkt->dts); number(pkt->duration);
    fwrite(pkt->data, 1, pkt->size, stdout);
}

static int decoder(const char *name, int bits, int channels)
{
    const int g722 = !strcmp(name, "g722");
    const AVCodec *codec = avcodec_find_decoder_by_name(name);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    AVDictionary *options = NULL;
    const int sizes[] = {2, 1, 7, 257, 999, 33, 1024, 1, 63};
    int ret, held_byte = 0;

    if (!codec || !ctx || !pkt || !frame) return 1;
    ctx->get_buffer2 = allocate_frame;
    if (channels) av_channel_layout_default(&ctx->ch_layout, channels);
    if (g722) av_dict_set_int(&options, "bits_per_codeword", bits, 0);
    else ctx->bits_per_coded_sample = bits;
    ret = avcodec_open2(ctx, codec, &options);
    if (!ret && av_dict_count(options)) return 2;
    av_dict_free(&options);
    number(bits); number(channels); number(ret);
    int valid = g722 ? bits >= 6 && bits <= 8 : bits >= 2 && bits <= 5 && channels <= 1;
    if (valid != (ret == 0)) return 2;
    if (valid) {
        number(ctx->sample_rate); number(ctx->ch_layout.nb_channels); number(ctx->sample_fmt);
        if (av_new_packet(pkt, 0) < 0) return 3;
        if (status(avcodec_send_packet(ctx, pkt)) != AVERROR(EINVAL)) return 3;
        av_packet_unref(pkt);
        for (size_t k = 0; k < sizeof(sizes) / sizeof(*sizes); k++) {
            int deny = k == 4, frames = 0;
            if (k == 6) {
                if (!drain_decoder(ctx, frame)) return 7;
                avcodec_flush_buffers(ctx);
                if (status(avcodec_receive_frame(ctx, frame)) != AVERROR(EAGAIN)) return 7;
                if (g722 && status(av_opt_set_int(ctx->priv_data, "bits_per_codeword",
                                                 bits == 8 ? 6 : bits + 1, 0)) < 0) return 7;
            }
            if (av_new_packet(pkt, sizes[k]) < 0) return 3;
            for (int i = 0; i < pkt->size; i++)
                pkt->data[i] = k == 0 || k == 7 ? 0xff : 29 + i * 157 + k * 31;
            pkt->pts = 173 * k; pkt->duration = 3 + k;
            refuse_frame = deny;
            if (status(avcodec_send_packet(ctx, pkt)) != (deny ? AVERROR(ENOMEM) : 0))
                return 5;
            av_packet_unref(pkt);
            while ((ret = avcodec_receive_frame(ctx, frame)) == 0) {
                int samples = g722 ? sizes[k] * 2 : sizes[k] * 8 / bits;
                if (frame->nb_samples != samples || frame->ch_layout.nb_channels != 1 ||
                    frame->format != AV_SAMPLE_FMT_S16) return 6;
                record_frame(frame);
                if (!held) {
                    held = av_frame_clone(frame);
                    if (!held || av_frame_make_writable(frame) < 0) return 4;
                    held_byte = frame->data[0][0];
                    frame->data[0][0] ^= 0xff;
                }
                frames++;
                av_frame_unref(frame);
            }
            if (status(ret) != AVERROR(EAGAIN) || frames != !deny || refuse_frame) return 6;
        }
        if (!drain_decoder(ctx, frame)) return 7;
    }
    avcodec_free_context(&ctx); av_frame_free(&frame); av_packet_free(&pkt);
    if (held) {
        if (held->data[0][0] != held_byte) return 8;
        record_frame(held);
        av_frame_free(&held);
    }
    return 0;
}

static int16_t signal_at(int i, uint32_t *noise)
{
    *noise = 1664525u * *noise + 1013904223u;
    switch (i / 37 % 5) {
    case 0: return 0;
    case 1: return i & 1 ? INT16_MIN : INT16_MAX;
    case 2: return (int16_t)(*noise >> 16);
    case 3: return (i & 255) * 128 - 16384;
    default: return (i & 7) - 4;
    }
}

static int encoder(const char *name, int bits, int depth, int requested, int rate,
                   int bitrate, int unofficial, int channels, int frames)
{
    const int g722 = !strcmp(name, "g722");
    const AVCodec *codec = avcodec_find_encoder_by_name(name);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc(), *held = NULL;
    AVDictionary *options = NULL;
    uint32_t noise = 17781291;
    int pos = 0, ret, held_byte = 0;

    if (!codec || !ctx || !frame || !pkt) return 10;
    av_channel_layout_default(&ctx->ch_layout, channels);
    ctx->sample_fmt = AV_SAMPLE_FMT_S16; ctx->sample_rate = rate;
    ctx->bit_rate = bitrate; ctx->time_base = (AVRational){1, rate};
    ctx->get_encode_buffer = allocate_packet; ctx->frame_size = requested; ctx->trellis = depth;
    if (unofficial) ctx->strict_std_compliance = FF_COMPLIANCE_UNOFFICIAL;
    if (!g722) av_dict_set_int(&options, "code_size", bits, 0);
    ret = avcodec_open2(ctx, codec, &options);
    if (!ret && av_dict_count(options)) return 11;
    av_dict_free(&options);
    number(bits); number(depth); number(requested); number(rate); number(bitrate); number(ret);
    int valid = channels == 1 && (g722 || ((rate == 8000 || unofficial) && bits >= 2 && bits <= 5));
    if (valid != (ret == 0)) return 11;
    if (valid) {
        number(ctx->bits_per_coded_sample); number(ctx->frame_size); number(ctx->bit_rate);
        number(ctx->initial_padding); number(ctx->trellis);
        for (int k = 0; k < frames; k++) {
            int size = ctx->frame_size, deny = frames > 3 && k == 1, seen = 0;
            if (g722 && depth == 3) {
                /* Reuse the allocated frontier after a greedy packet. */
                if (k == 2) ctx->trellis = 0;
                if (k == 3) ctx->trellis = 2;
            }
            if (k + 1 == frames) size = size > 7 ? 7 : 1;
            frame->nb_samples = size; frame->format = ctx->sample_fmt;
            frame->sample_rate = ctx->sample_rate; frame->pts = pos;
            if (av_channel_layout_copy(&frame->ch_layout, &ctx->ch_layout) < 0 ||
                av_frame_get_buffer(frame, 0) < 0) return 12;
            int16_t *samples = (int16_t *)frame->data[0];
            /* Even the shortest trellis frames start with nonzero PCM. */
            for (int n = 0; n < size; n++) samples[n] = signal_at(79 + pos++, &noise);
            refuse_packet = deny;
            if (status(avcodec_send_frame(ctx, frame)) != (deny ? AVERROR(ENOMEM) : 0))
                return 14;
            av_frame_unref(frame);
            while ((ret = avcodec_receive_packet(ctx, pkt)) == 0) {
                int bytes = g722 ? (size + 1) / 2 : (size * ctx->bits_per_coded_sample + 7) / 8;
                if (pkt->size != bytes) return 15;
                record_packet(pkt);
                if (!held) {
                    held = av_packet_clone(pkt);
                    if (!held || av_packet_make_writable(pkt) < 0) return 13;
                    held_byte = pkt->data[0];
                    pkt->data[0] ^= 0xff;
                }
                seen++;
                av_packet_unref(pkt);
            }
            if (status(ret) != AVERROR(EAGAIN) || seen != !deny || refuse_packet) return 15;
        }
        if (status(avcodec_send_frame(ctx, NULL)) != 0 ||
            status(avcodec_receive_packet(ctx, pkt)) != AVERROR_EOF) return 16;
    }
    avcodec_free_context(&ctx); av_frame_free(&frame); av_packet_free(&pkt);
    if (held) {
        if (held->data[0] != held_byte) return 17;
        record_packet(held);
        av_packet_free(&held);
    }
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 2) return 20;
    av_log_set_level(AV_LOG_QUIET);
    int ret;
    if (!strcmp(argv[1], "g722")) {
        for (int bits = 5; bits <= 9; bits++)
            if ((ret = decoder("g722", bits, 0))) return ret;
        if ((ret = decoder("g722", 8, 2))) return ret;
        for (int depth = 0; depth <= 16; depth++)
            if ((ret = encoder("g722", 8, depth, depth == 3 ? 514 : depth ? 8 : 0,
                               16000, 0, 0, 1, depth == 3 || !depth ? 5 : 2))) return ret;
        if ((ret = encoder("g722", 8, -1, 1, 16000, 0, 0, 1, 2)) ||
            (ret = encoder("g722", 8, 17, 9, 16000, 0, 0, 1, 2)) ||
            (ret = encoder("g722", 8, 0, 32770, 16000, 0, 0, 1, 2)) ||
            (ret = encoder("g722", 8, 0, 0, 16000, 0, 0, 2, 0))) return ret;
    } else if (!strcmp(argv[1], "g726")) {
        const char *names[] = {"g726", "g726le"};
        for (int order = 0; order < 2; order++) {
            for (int bits = 1; bits <= 6; bits++) {
                if ((ret = decoder(names[order], bits, 0)) ||
                    (ret = encoder(names[order], bits, 0, 0, 8000, 0, 0, 1, 5))) return ret;
            }
            if ((ret = decoder(names[order], 4, 2)) ||
                (ret = encoder(names[order], 3, 0, 0, 16000, 0, 0, 1, 0)) ||
                (ret = encoder(names[order], 3, 0, 0, 16000, 79000, 1, 1, 2)) ||
                (ret = encoder(names[order], 3, 0, 0, 8000, 0, 0, 2, 0))) return ret;
        }
    } else return 21;
    return ferror(stdout) != 0;
}
