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
#include "libavutil/intreadwrite.h"

typedef struct Client {
    AVCodecContext *ctx;
    AVFrame *frame;
    AVPacket *packet;
    FILE *pcm;
    unsigned allocations, denied, frames;
} Client;

static void diagnostic(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING) vfprintf(stderr, format, args);
}

static int allocate(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    Client *c = ctx->opaque;
    if (++c->allocations == c->denied) {
        puts("allocation refused");
        return AVERROR(ENOMEM);
    }
    assert(frame->format == AV_SAMPLE_FMT_FLT && frame->ch_layout.nb_channels == 1);
    int size = frame->nb_samples * 4;
    frame->buf[0] = av_buffer_alloc(size + 32);
    assert(frame->buf[0]);
    frame->data[0] = frame->buf[0]->data;
    frame->extended_data = frame->data;
    frame->linesize[0] = size + 32;
    memset(frame->data[0], 0xa5, size + 32);
    return 0;
}

static int send(Client *c, const uint8_t *data, int size, int64_t pts)
{
    if (data) {
        assert(av_new_packet(c->packet, size) == 0);
        memcpy(c->packet->data, data, size);
        c->packet->pts = c->packet->dts = pts;
        c->packet->duration = 160 * (size / 38);
    }
    int rc = avcodec_send_packet(c->ctx, data ? c->packet : NULL);
    printf("send %d %d\n", size, rc);
    av_packet_unref(c->packet);
    if (rc < 0) return rc;
    while ((rc = avcodec_receive_frame(c->ctx, c->frame)) >= 0) {
        AVFrame *frame = c->frame;
        assert(frame->nb_samples == 160 && frame->format == AV_SAMPLE_FMT_FLT);
        assert(frame->ch_layout.order == AV_CHANNEL_ORDER_NATIVE &&
               frame->ch_layout.u.mask == AV_CH_LAYOUT_MONO);
        printf("frame %d %"PRId64" %"PRId64"\n", frame->nb_samples, frame->pts, frame->duration);
        for (int i = 0; i < frame->nb_samples; ++i) {
            uint8_t word[4];
            AV_WL32(word, AV_RN32(frame->data[0] + 4*i));
            assert(fwrite(word, 1, sizeof(word), c->pcm) == sizeof(word));
        }
        for (int i = frame->nb_samples * 4; i < frame->linesize[0]; ++i)
            assert(frame->data[0][i] == 0xa5);
        ++c->frames;
        av_frame_unref(frame);
    }
    printf("receive %d\n", rc);
    return rc == AVERROR(EAGAIN) ? 0 : rc;
}

int main(int argc, char **argv)
{
    assert(argc == 6);
    FILE *source = fopen(argv[1], "rb");
    const char *mode = argv[4];
    int rounding[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    assert(source && fesetround(rounding[atoi(argv[5])]) == 0);
    av_log_set_callback(diagnostic);
    const AVCodec *codec = avcodec_find_decoder_by_name("real_288");
    Client c = { avcodec_alloc_context3(codec), av_frame_alloc(), av_packet_alloc(), fopen(argv[2],"wb") };
    assert(codec && codec->id == AV_CODEC_ID_RA_288 && c.ctx && c.frame && c.packet && c.pcm);
    c.ctx->block_align = atoi(argv[3]);
    c.ctx->sample_rate = 8000;
    c.ctx->pkt_timebase = (AVRational){1,8000};
    c.ctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO;
    c.ctx->thread_count = 1;
    c.ctx->opaque = &c;
    c.ctx->get_buffer2 = allocate;
    if (!strcmp(mode,"bitexact")) c.ctx->flags |= AV_CODEC_FLAG_BITEXACT;
    if (!strcmp(mode,"deny")) c.denied = 2;
    int rc = avcodec_open2(c.ctx, codec, NULL);
    printf("open %d\n", rc);
    if (!rc) {
        assert(c.ctx->sample_fmt == AV_SAMPLE_FMT_FLT && c.ctx->ch_layout.u.mask == AV_CH_LAYOUT_MONO);
        uint8_t data[76];
        size_t n, step = !strcmp(mode,"pairs") ? sizeof(data) : 38;
        int64_t pts = 123;
        while (rc >= 0 && (n = fread(data, 1, step, source))) {
            rc = send(&c, data, n, pts);
            pts += 160 * (n / 38);
            if (!strcmp(mode,"flush") && c.frames == 1) {
                avcodec_flush_buffers(c.ctx);
                puts("flush");
            }
        }
        if (rc >= 0) send(&c, NULL, 0, pts);
        if (!strcmp(mode,"replay")) {
            avcodec_flush_buffers(c.ctx);
            rewind(source);
            assert(fread(data,1,38,source) == 38);
            send(&c,data,38,123);
            send(&c,NULL,0,283);
        }
    }
    fclose(source);
    fclose(c.pcm);
    av_packet_free(&c.packet);
    av_frame_free(&c.frame);
    avcodec_free_context(&c.ctx);
    return 0;
}
