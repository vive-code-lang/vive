/* Exercise FFmpeg's public MPEG Layer II encoder and packet API. */
#include <errno.h>
#include <fenv.h>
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

static void encode(int fixed, int rate, int channels, int64_t bitrate, int format, int rounding, int refused)
{
    static int number;
    static const int modes[] = {FE_TONEAREST, FE_TOWARDZERO, FE_UPWARD, FE_DOWNWARD};
    if (fesetround(modes[rounding])) exit(2);
    const AVCodec *codec = avcodec_find_encoder_by_name(fixed ? "mp2fixed" : "mp2");
    if (!codec) exit(2);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    int countdown = refused;
    ctx->bit_rate = bitrate;
    ctx->sample_rate = rate;
    ctx->sample_fmt = format;
    ctx->time_base = (AVRational){1, 90000};
    av_channel_layout_default(&ctx->ch_layout, channels);
    if (refused) {
        ctx->opaque = &countdown;
        ctx->get_encode_buffer = fail_buffer;
    }
    event(1, ++number, fixed, rate, channels, bitrate, rounding, refused);
    int status = avcodec_open2(ctx, codec, NULL);
    event(2, status, ctx->bit_rate, ctx->frame_size, ctx->initial_padding, ctx->sample_fmt,
          ctx->ch_layout.nb_channels, ctx->sample_rate);
    if (status < 0) { avcodec_free_context(&ctx); return; }
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    frame->format = ctx->sample_fmt;
    frame->sample_rate = ctx->sample_rate;
    frame->nb_samples = 1152;
    if (av_channel_layout_copy(&frame->ch_layout, &ctx->ch_layout) < 0 || av_frame_get_buffer(frame, 0) < 0) exit(2);
    receive(ctx, pkt);
    uint32_t seed = rate + channels;
    for (int group = 0; group < 6; group++) {
        if (av_frame_make_writable(frame) < 0) exit(2);
        frame->nb_samples = group == 5 ? 287 : 1152;
        int16_t *samples = (int16_t *)frame->data[0];
        for (int i = 0; i < frame->nb_samples * channels; i++) {
            seed = 1664525 * seed + 1013904223u;
            int ch = i % channels, at = i / channels;
            int sample = group == 0 ? 0 : group == 1 ? (at == 31 + ch ? INT16_MIN : 0) :
                        group == 2 ? (at & 1 ? INT16_MIN : INT16_MAX) :
                        group == 3 ? ((at * (149 + ch * 301)) & 65535) - 32768 : (int)(seed >> 16) - 32768;
            samples[i] = sample;
        }
        frame->pts = group == 3 ? AV_NOPTS_VALUE : group * 3000 - 731;
        status = avcodec_send_frame(ctx, frame);
        event(3, group, status, 0, 0, 0, 0, 0);
        receive(ctx, pkt);
    }
    for (int i = 0; i < 2; i++) {
        status = avcodec_send_frame(ctx, NULL);
        event(7, status, 0, 0, 0, 0, 0, 0);
        receive(ctx, pkt);
    }
    av_frame_free(&frame); av_packet_free(&pkt); avcodec_free_context(&ctx);
}

int main(void)
{
    static const int rates[] = {44100, 48000, 32000, 22050, 24000, 16000};
    static const int kbps[2][14] = {
        {32,48,56,64,80,96,112,128,160,192,224,256,320,384},
        {8,16,24,32,40,48,56,64,80,96,112,128,144,160}
    };
    av_log_set_level(AV_LOG_QUIET);
    for (int fixed = 0; fixed < 2; fixed++) {
        for (int r = 0; r < 6; r++) for (int ch = 1; ch <= 2; ch++) {
            for (int k = 0; k < 14; k++)
                encode(fixed, rates[r], ch, kbps[r >= 3][k] * 1000, AV_SAMPLE_FMT_S16, 0, 0);
            encode(fixed, rates[r], ch, 0, AV_SAMPLE_FMT_S16, 0, 0);
        }
        for (int mode = 0; mode < 4; mode++)
            encode(fixed, 44100, 2, 128999, AV_SAMPLE_FMT_S16, mode, 0);
        encode(fixed, 32000, 2, 96000, AV_SAMPLE_FMT_S16, 0, 3);
        encode(fixed, 44100, 1, 123000, AV_SAMPLE_FMT_S16, 0, 0);
        encode(fixed, 12000, 1, 32000, AV_SAMPLE_FMT_S16, 0, 0);
        encode(fixed, 48000, 3, 192000, AV_SAMPLE_FMT_S16, 0, 0);
        encode(fixed, 48000, 2, 192000, AV_SAMPLE_FMT_FLT, 0, 0);
    }
    return fflush(stdout) != 0;
}
