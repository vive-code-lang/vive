/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include "libavutil/opt.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/avcodec.h"
#include "libavutil/channel_layout.h"
#include "libavutil/log.h"

static void event(int kind, int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f, int64_t g)
{
    const int64_t record[] = {kind, a, b, c, d, e, f, g};
    if (fwrite(record, sizeof(*record), 8, stdout) != 8) exit(2);
}

static int fail_buffer(AVCodecContext *ctx, AVPacket *pkt, int flags)
{
    int *remaining = ctx->opaque;
    if (--*remaining == 0) return AVERROR(ENOMEM);
    return avcodec_default_get_encode_buffer(ctx, pkt, flags);
}

static void receive(AVCodecContext *ctx, AVPacket *pkt)
{
    int status;
    while ((status = avcodec_receive_packet(ctx, pkt)) >= 0) {
        event(5, pkt->size, pkt->pts, pkt->dts, pkt->duration, pkt->flags, pkt->side_data_elems, 0);
        if (fwrite(pkt->data, 1, pkt->size, stdout) != (size_t)pkt->size) exit(2);
        for (int i = 0; i < pkt->side_data_elems; i++) {
            AVPacketSideData *sd = &pkt->side_data[i];
            event(6, sd->size, sd->type, 0, 0, 0, 0, 0);
            if (fwrite(sd->data, 1, sd->size, stdout) != sd->size) exit(2);
        }
        av_packet_unref(pkt);
    }
    event(4, status, 0, 0, 0, 0, 0, 0);
}

static void fill(AVFrame *f, int seed)
{
    int planar = av_sample_fmt_is_planar(f->format);
    enum AVSampleFormat type = av_get_packed_sample_fmt(f->format);
    for (int i = 0; i < f->nb_samples; i++) {
        for (int c = 0; c < f->ch_layout.nb_channels; c++) {
            uint32_t value = (i + seed * 1152u + c * 713u) * 2654435761u;
            int k = planar ? i : i * f->ch_layout.nb_channels + c;
            uint8_t *data = f->extended_data[planar ? c : 0];
            if (type == AV_SAMPLE_FMT_FLT) ((float *)data)[k] = (int32_t)value / 2147483648.0f;
            else if (type == AV_SAMPLE_FMT_S32) ((int32_t *)data)[k] = value;
            else ((int16_t *)data)[k] = value >> 16;
        }
    }
}

int main(int argc, char **argv)
{
    const AVCodec *codec = avcodec_find_encoder_by_name(argv[1]);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *pkt = av_packet_alloc();
    AVDictionary *opts = NULL;
    int count = atoi(argv[7]), tail = atoi(argv[8]), pts_mode = atoi(argv[9]), refused = atoi(argv[10]);
    ctx->sample_fmt = av_get_sample_fmt(argv[2]);
    ctx->sample_rate = atoi(argv[3]);
    av_channel_layout_default(&ctx->ch_layout, atoi(argv[4]));
    ctx->time_base = (AVRational){1, atoi(argv[5])};
    ctx->bit_rate = atoll(argv[6]);
    if (refused) { ctx->opaque = &refused; ctx->get_encode_buffer = fail_buffer; }
    for (int i = 11; i+1 < argc; i += 2) av_dict_set(&opts, argv[i], argv[i+1], 0);
    int rc = avcodec_open2(ctx, codec, &opts);
    event(2, rc, ctx->bit_rate, ctx->frame_size, ctx->initial_padding, ctx->sample_fmt, ctx->ch_layout.nb_channels, ctx->sample_rate);
    if (rc >= 0) {
        for (int i = 0; i < count; i++) {
            AVFrame *f = av_frame_alloc();
            f->format = ctx->sample_fmt;
            f->sample_rate = ctx->sample_rate;
            av_channel_layout_copy(&f->ch_layout, &ctx->ch_layout);
            f->nb_samples = i+1 == count && tail ? FFMIN(tail,ctx->frame_size) : ctx->frame_size;
            f->pts = av_rescale_q((int64_t)(i-2)*ctx->frame_size + (i>2 ? 461 : 0), (AVRational){1,ctx->sample_rate},ctx->time_base);
            if (pts_mode == 1 || (pts_mode == 2 && (i & 1))) f->pts = AV_NOPTS_VALUE;
            if (av_frame_get_buffer(f, 0) < 0) return 2;
            fill(f, i);
            rc = avcodec_send_frame(ctx, f);
            event(3, i, rc, f->nb_samples, f->pts, 0, 0, 0);
            av_frame_free(&f);
            receive(ctx, pkt);
            if (rc < 0) break;
        }
        for (int i = 0; i < 2; i++) {
            event(7, avcodec_send_frame(ctx,NULL), 0, 0, 0, 0, 0, 0);
            receive(ctx, pkt);
        }
    }
    av_dict_free(&opts);
    avcodec_free_context(&ctx);
    av_packet_free(&pkt);
    return 0;
}
