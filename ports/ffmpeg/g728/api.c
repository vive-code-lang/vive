/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"

typedef struct Client {
    AVFrame *held;
    AVPacket *packet;
    AVFrame *frame;
    FILE *pcm;
    unsigned calls, refuse;
    uint8_t *saved;
    size_t saved_size;
} Client;

static void diagnostic(void *ctx, int level, const char *text, va_list args)
{
    if (level <= AV_LOG_WARNING) vfprintf(stderr, text, args);
}

static int allocate(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    Client *c = ctx->opaque;
    printf("allocate %d\n", frame->nb_samples);
    if (++c->calls == c->refuse)
        return AVERROR(ENOMEM);
    int n = frame->nb_samples * (int)sizeof(float);
    frame->buf[0] = av_buffer_alloc(n + 32);
    assert(frame->buf[0]);
    frame->linesize[0] = n + 32;
    frame->data[0] = frame->buf[0]->data;
    frame->extended_data = frame->data;
    memset(frame->data[0], 0xa5, frame->linesize[0]);
    return 0;
}

static int send(AVCodecContext *ctx, const uint8_t *data, int count, int64_t pts)
{
    Client *c = ctx->opaque;
    if (data) {
        assert(av_new_packet(c->packet, count) == 0);
        memcpy(c->packet->data, data, count);
        c->packet->pts = c->packet->dts = pts;
        c->packet->duration = count / 5 * 20;
    }
    int rc = avcodec_send_packet(ctx, data ? c->packet : NULL);
    printf("send %d %d\n", count, rc);
    av_packet_unref(c->packet);
    if (rc < 0) return rc;
    while ((rc = avcodec_receive_frame(ctx, c->frame)) >= 0) {
        AVFrame *frame = c->frame;
        int size = frame->nb_samples * (int)sizeof(float);
        assert(frame->format == AV_SAMPLE_FMT_FLT && frame->ch_layout.u.mask == AV_CH_LAYOUT_MONO);
        printf("frame %d %"PRId64" %"PRId64" %d\n", frame->nb_samples, frame->pts,
               frame->duration, frame->sample_rate);
        assert(fwrite(frame->data[0], 1, size, c->pcm) == size);
        for (int i = size; i < frame->linesize[0]; i++) assert(frame->data[0][i] == 0xa5);
        if (!c->held) {
            c->held = av_frame_clone(frame);
            c->saved = malloc(size);
            assert(c->held && c->saved);
            c->saved_size = size;
            memcpy(c->saved, frame->data[0], size);
        }
        av_frame_unref(frame);
    }
    printf("receive %d\n", rc);
    return rc == AVERROR(EAGAIN) ? 0 : rc;
}

int main(int argc, char **argv)
{
    assert(argc == 7);
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    const char *action = argv[4];
    int step = atoi(argv[3]), rate = atoi(argv[6]);
    assert(fesetround(modes[atoi(argv[5])]) == 0);
    av_log_set_callback(diagnostic);
    FILE *input = fopen(argv[1], "rb");
    Client c = {.packet = av_packet_alloc(), .frame = av_frame_alloc(), .pcm = fopen(argv[2], "wb")};
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_G728);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    assert(input && c.packet && c.frame && c.pcm && ctx && codec && strcmp(codec->name, "g728") == 0);
    ctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO;
    ctx->sample_rate = rate;
    ctx->pkt_timebase = (AVRational){1, rate ? rate : 8000};
    ctx->get_buffer2 = allocate;
    ctx->opaque = &c;
    ctx->thread_count = 1;
    if (strcmp(action, "bitexact") == 0) ctx->flags |= AV_CODEC_FLAG_BITEXACT;
    if (strcmp(action, "refuse") == 0) c.refuse = 2;
    assert(avcodec_open2(ctx, codec, NULL) == 0);
    assert(ctx->sample_rate == (rate ? rate : 8000) && ctx->ch_layout.u.mask == AV_CH_LAYOUT_MONO);
    uint8_t *data = malloc(step);
    assert(data);
    int64_t pts = 44;
    int rc = 0, size;
    while (rc >= 0 && (size = fread(data, 1, step, input))) {
        rc = send(ctx, data, size, pts);
        pts += size / 5 * 20;
        if (c.calls == 1 && strcmp(action, "flush") == 0) {
            avcodec_flush_buffers(ctx);
            puts("flush");
        }
    }
    if (rc >= 0) send(ctx, NULL, 0, pts);
    if (strcmp(action, "replay") == 0) {
        avcodec_flush_buffers(ctx);
        rewind(input);
        size = fread(data, 1, step, input);
        send(ctx, data, size, 44);
        send(ctx, NULL, 0, pts);
    }
    avcodec_free_context(&ctx);
    if (c.held) assert(memcmp(c.held->data[0], c.saved, c.saved_size) == 0);
    av_frame_free(&c.held);
    av_frame_free(&c.frame);
    av_packet_free(&c.packet);
    free(c.saved);
    free(data);
    fclose(input);
    fclose(c.pcm);
    return 0;
}
