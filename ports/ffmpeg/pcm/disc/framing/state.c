/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"

static void codec_log(void *ctx, int level, const char *fmt, va_list ap)
{
    if (level <= AV_LOG_WARNING || (getenv("DISC_FRAMING_DEBUG") && strstr(fmt, "pcm_"))) {
        fprintf(stderr, "LOG %d ", level);
        vfprintf(stderr, fmt, ap);
    }
}

typedef struct BufferFault { int ordinal, calls; } BufferFault;
static int fault_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    BufferFault *f = ctx->opaque;
    if (f->calls++ == f->ordinal)
        return AVERROR(ENOMEM);
    return avcodec_default_get_buffer2(ctx, frame, flags);
}

static void state(AVCodecContext *ctx, int i, char op, int ret)
{
    fprintf(stderr, "STATE %d %c %d %d %d %d %d %d %" PRIx64 " %" PRId64 " %d %d\n", i, op, ret,
            ctx->sample_fmt, ctx->sample_rate, ctx->bits_per_coded_sample, ctx->bits_per_raw_sample,
            ctx->ch_layout.nb_channels, ctx->ch_layout.u.mask, ctx->bit_rate, ctx->frame_size, ctx->block_align);
}

int main(int argc, char **argv)
{
    if (argc != 2 && argc != 6)
        return 2;
    const AVCodec *codec = argc == 2 ? avcodec_find_decoder_by_name(argv[1]) : avcodec_find_encoder_by_name(argv[1]);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    if (!codec || !ctx || !frame || !pkt)
        return 2;
    av_log_set_callback(codec_log);
    if (getenv("DISC_FRAMING_DEBUG"))
        ctx->debug = FF_DEBUG_PICT_INFO | FF_DEBUG_BITSTREAM;
    BufferFault fault = {0};
    if (getenv("DISC_FRAMING_FAIL_ALLOC")) {
        fault.ordinal = atoi(getenv("DISC_FRAMING_FAIL_ALLOC"));
        ctx->opaque = &fault;
        ctx->get_buffer2 = fault_buffer;
    }
    if (argc == 6) {
        av_channel_layout_from_mask(&ctx->ch_layout, strtoull(argv[2], NULL, 0));
        ctx->sample_rate = atoi(argv[3]);
        ctx->sample_fmt = atoi(argv[4]) == 16 ? AV_SAMPLE_FMT_S16 : AV_SAMPLE_FMT_S32;
        ctx->frame_size = atoi(argv[5]);
        ctx->time_base = (AVRational){1, ctx->sample_rate};
    }
    int ret = avcodec_open2(ctx, codec, NULL);
    state(ctx, -1, 'O', ret);
    if (ret >= 0 && argc == 2) {
        uint8_t len[4];
        for (int i = 0; fread(len, 1, 4, stdin) == 4; i++) {
            int n = AV_RB32(len);
            if (av_new_packet(pkt, n + 1) < 0)
                return 2;
            pkt->data++;
            pkt->size--;
            pkt->pts = 43 + i;
            if (fread(pkt->data, 1, n, stdin) != (size_t)n)
                return 2;
            ret = avcodec_send_packet(ctx, pkt);
            state(ctx, i, 'S', ret);
            av_packet_unref(pkt);
            while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
                size_t bytes = (size_t)frame->nb_samples * frame->ch_layout.nb_channels *
                               av_get_bytes_per_sample(frame->format);
                state(ctx, i, 'F', ret);
                fprintf(stderr, "FRAME %d %" PRId64 " %d %zu\n", i, frame->pts, frame->nb_samples, bytes);
                fwrite(frame->data[0], 1, bytes, stdout);
                av_frame_unref(frame);
            }
            state(ctx, i, 'N', ret);
        }
    }
    av_packet_free(&pkt);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return 0;
}
