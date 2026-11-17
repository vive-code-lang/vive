/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise public send/receive, delayed output, a short last frame and errors. */
#include "libavcodec/avcodec.h"
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "libavutil/opt.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct Scenario {
    const char *name;
    int channels, rate, bitrate, strict, qscale;
    int frames, tail, queue, after_tail;
    uint32_t bad_sample;
} Scenario;

static const Scenario cases[] = {
    { "drain-empty",       1, 48000,  64000, 0, 0, 0, 0,    0, 0, 0 },
    { "one-sample",        1,  8000,  18000, 1, 0, 1, 1,    0, 0, 0 },
    { "short-after-full",  2, 48000,  63000, 1, 0, 4, 93,   0, 1, 0 },
    { "queued-stereo",     2, 44100, 128000, 0, 0, 11, 0,   1, 0, 0 },
    { "queued-strict",     2, 44100,  96000, 1, 0,  6, 61,  1, 0, 0 },
    { "surround-low",      6, 32000, 192000, 0, 0,  7, 1011,1, 0, 0 },
    { "quality-tail",      2, 96000, 192000, 0, 1,  6, 733, 0, 0, 0 },
    { "nan",               2, 48000,  64000, 1, 0,  8, 0,   0, 0, 0x7fc00001 },
    { "positive-infinity", 1, 22050,  40000, 0, 0,  8, 0,   0, 0, 0x7f800000 },
    { "negative-infinity", 2, 48000,  64000, 0, 0,  8, 0,   0, 0, 0xff800000 },
    { "large-finite",      6, 48000, 192000, 1, 0,  8, 0,   0, 0, 0x6f800000 }
};

static FILE *bytes;
static int packets, bad_input, backpressure, eof, post_error_packets;

static int receive(AVCodecContext *ctx, AVPacket *pkt)
{
    int rc = avcodec_receive_packet(ctx, pkt);
    printf("R %d %"PRId64, rc, ctx->frame_num);
    if (rc == 0) {
        printf(" %"PRId64" %"PRId64" %"PRId64" %d %d %d", pkt->pts, pkt->dts, pkt->duration,
               pkt->flags, pkt->size, pkt->side_data_elems);
        av_assert0(fwrite(pkt->data, 1, pkt->size, bytes) == pkt->size);
        for (int i = 0; i < pkt->side_data_elems; i++) {
            AVPacketSideData *sd = &pkt->side_data[i];
            printf(" %d %zu", sd->type, sd->size);
            av_assert0(fwrite(sd->data, 1, sd->size, bytes) == sd->size);
        }
        packets++;
        post_error_packets += bad_input != 0;
    } else {
        bad_input += rc == AVERROR(EINVAL);
        eof += rc == AVERROR_EOF;
        av_assert0(rc == AVERROR(EAGAIN) || rc == AVERROR_EOF || rc == AVERROR(EINVAL));
    }
    putchar('\n');
    av_packet_unref(pkt);
    return rc;
}

static int send(AVCodecContext *ctx, AVFrame *frame)
{
    int rc = avcodec_send_frame(ctx, frame);
    printf("S %d %"PRId64" %d %"PRId64"\n", !!frame, frame ? frame->pts : AV_NOPTS_VALUE,
           rc, ctx->frame_num);
    bad_input += rc == AVERROR(EINVAL);
    backpressure += rc == AVERROR(EAGAIN);
    return rc;
}

static AVFrame *samples(const AVCodecContext *ctx, const Scenario *s, int index,
                        int size, int64_t pts)
{
    AVFrame *frame = av_frame_alloc();
    av_assert0(frame && !av_channel_layout_copy(&frame->ch_layout, &ctx->ch_layout));
    frame->format = ctx->sample_fmt;
    frame->sample_rate = ctx->sample_rate;
    frame->nb_samples = size;
    frame->pts = pts;
    av_assert0(av_frame_get_buffer(frame, 0) >= 0);
    for (int ch = 0; ch < s->channels; ch++) {
        float *dst = (float *)frame->extended_data[ch];
        uint32_t seq = (1 + index * 7 + ch * 31) * 0x7194625u;
        for (int k = 0; k < size; k++) {
            seq = 1664525u * seq + 1013904223u;
            float noise = ((int)(seq >> 16) - 32768) * (1.0f / 262144);
            dst[k] = (index % 4 == 2) ? noise : 0.015625f * (float)((k + 31 * ch) % 7);
            if (k == (13 + 19 * ch) % size && index % 3 == 0)
                dst[k] = 0.875f;
        }
        if (s->bad_sample && index == 2 && ch == s->channels - 1)
            dst[size / 2] = av_int2float(s->bad_sample);
    }
    return frame;
}

static void drain_available(AVCodecContext *ctx, AVPacket *pkt)
{
    while (receive(ctx, pkt) == 0) {}
}

static void exercise(const Scenario *s, const char *coder)
{
    const AVCodec *codec = avcodec_find_encoder_by_name("aac");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVDictionary *options = NULL;
    AVPacket *pkt = av_packet_alloc();
    av_assert0(codec && ctx && pkt);
    ctx->sample_rate = s->rate;
    ctx->sample_fmt = AV_SAMPLE_FMT_FLTP;
    ctx->bit_rate = s->bitrate;
    ctx->time_base = (AVRational){1, s->rate};
    av_channel_layout_default(&ctx->ch_layout, s->channels);
    if (s->strict)
        ctx->bit_rate_tolerance = 0;
    if (s->qscale) {
        ctx->flags |= AV_CODEC_FLAG_QSCALE;
        ctx->global_quality = 2 * FF_QP2LAMBDA;
    }
    av_dict_set(&options, "aac_coder", coder, 0);
    av_assert0(avcodec_open2(ctx,codec,&options) == 0 && !av_dict_count(options));
    printf("CASE %s %s %d %d %d\n", s->name,coder,ctx->frame_size,ctx->initial_padding,ctx->extradata_size);
    av_assert0(fwrite(ctx->extradata,1,ctx->extradata_size,bytes) == ctx->extradata_size);
    int64_t pts = -211;
    int closed_after_bad = 0;
    packets = bad_input = backpressure = eof = post_error_packets = 0;
    av_assert0(receive(ctx,pkt) == AVERROR(EAGAIN));
    for (int i = 0; i < s->frames + s->after_tail; i++) {
        int size = i == s->frames - 1 && s->tail ? s->tail : ctx->frame_size;
        AVFrame *frame = samples(ctx,s,i,size,pts);
        int rc;
        while ((rc = send(ctx,frame)) == AVERROR(EAGAIN))
            av_assert0(receive(ctx,pkt) == 0);
        if (s->after_tail && i == s->frames)
            av_assert0(rc == AVERROR(EINVAL));
        else if (!s->bad_sample)
            av_assert0(rc == 0);
        av_frame_free(&frame);
        pts += size;
        if (!s->queue || i % 4 == 3)
            drain_available(ctx,pkt);
        if (s->bad_sample && bad_input && !strcmp(coder,"twoloop")) {
            /* A fatal transform error can be followed by closing the encoder. */
            closed_after_bad = 1;
            break;
        }
    }
    if (!closed_after_bad) {
        int rc;
        while ((rc = send(ctx,NULL)) == AVERROR(EAGAIN))
            av_assert0(receive(ctx,pkt) == 0);
        av_assert0(rc == 0 || rc == AVERROR(EINVAL));
        do { rc = receive(ctx,pkt); } while (rc == 0 || rc == AVERROR(EINVAL));
        av_assert0(rc == AVERROR_EOF);
        av_assert0(receive(ctx,pkt) == AVERROR_EOF);
        av_assert0(send(ctx,NULL) == AVERROR_EOF);
    }
    av_assert0(!s->bad_sample || bad_input);
    av_assert0(!s->queue || backpressure);
    printf("END %s %s %d %d %d %d %d\n",s->name,coder,packets,bad_input,backpressure,eof,post_error_packets);
    av_packet_free(&pkt);
    avcodec_free_context(&ctx);
}

int main(int argc, char **argv)
{
    av_assert0(argc == 2);
    bytes = fopen(argv[1],"wb");
    av_assert0(bytes);
    av_log_set_level(AV_LOG_QUIET);
    setvbuf(stdout,NULL,_IOLBF,0);
    for (int c=0;c<2;c++)
        for (size_t i=0;i<FF_ARRAY_ELEMS(cases);i++)
            exercise(&cases[i], c ? "twoloop" : "fast");
    av_assert0(fclose(bytes) == 0);
}
