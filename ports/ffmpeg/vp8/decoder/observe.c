/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"
#include "libavformat/avformat.h"
#include "libavutil/adler32.h"
#include "libavutil/avassert.h"
#include "libavutil/buffer.h"
#include "libavutil/error.h"
#include "libavutil/imgutils.h"

typedef struct Trace {
    int allocated, released, fail_at, formats, reject_format, inverted;
    FILE *output;
} Trace;

typedef struct Lease {
    AVBufferRef *owner;
    Trace *trace;
    int serial;
} Lease;

static void release(void *opaque, uint8_t *data)
{
    Lease *b = opaque;
    av_assert0(b->owner->data == data);
    b->trace->released++;
    printf(" release%d", b->serial);
    av_buffer_unref(&b->owner);
    av_free(b);
}

static enum AVPixelFormat get_format(AVCodecContext *ctx, const enum AVPixelFormat *formats)
{
    Trace *t = ctx->opaque;
    t->formats++;
    printf(" format%d/", t->formats);
    for (int i = 0; formats[i] != AV_PIX_FMT_NONE; i++)
        printf("%d,", formats[i]);
    if (t->reject_format && t->formats == 1)
        return AV_PIX_FMT_NONE;
    return AV_PIX_FMT_YUV420P;
}

static int allocate(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    Trace *t = ctx->opaque;
    int id = ++t->allocated;
    printf(" alloc%d/%d", id, !!(flags & AV_GET_BUFFER_FLAG_REF));
    if (id == t->fail_at)
        return AVERROR(ENOMEM);
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret < 0)
        return ret;
    for (int plane = 0; plane < 3; plane++) {
        int w = plane ? (frame->width + 1) / 2 : frame->width;
        int h = plane ? (frame->height + 1) / 2 : frame->height;
        for (int y = 0; y < h; y++)
            memset(frame->data[plane] + y * frame->linesize[plane], (id * 29 + plane * 47 + y) & 255, w);
    }
    if (t->inverted) {
        int rows = FFALIGN(frame->height, 16);
        for (int i = 0; i < 3; i++) {
            int h = i ? rows / 2 : rows;
            frame->data[i] += (ptrdiff_t)(h - 1) * frame->linesize[i];
            frame->linesize[i] = -frame->linesize[i];
        }
    }
    Lease *b = av_mallocz(sizeof(*b));
    av_assert0(b);
    b->owner = frame->buf[0];
    b->trace = t;
    b->serial = id;
    frame->buf[0] = av_buffer_create(b->owner->data, b->owner->size, release, b, 0);
    av_assert0(frame->buf[0]);
    return 0;
}

static uint32_t pixels(const AVFrame *f, FILE *out)
{
    AVAdler sum = 1;
    for (int i = 0; i < 3; i++) {
        int w = i ? (f->width + 1) / 2 : f->width;
        int h = i ? (f->height + 1) / 2 : f->height;
        const uint8_t *p = f->data[i];
        for (int y = 0; y < h; y++, p += f->linesize[i]) {
            sum = av_adler32_update(sum, p, w);
            if (out)
                av_assert0(fwrite(p, 1, w, out) == w);
        }
    }
    return sum;
}

static int receive(AVCodecContext *ctx, AVFrame *frame, AVFrame **hold, unsigned *count)
{
    int ret;
    while ((ret = avcodec_receive_frame(ctx, frame)) == 0) {
        uint32_t sum = pixels(frame, ((Trace *)ctx->opaque)->output);
        printf(" frame%d/%d/%"PRId64"/%d/%d/%d/%d/%"PRIx32, frame->width, frame->height,
               frame->pts, frame->pict_type, !!(frame->flags & AV_FRAME_FLAG_KEY),
               frame->color_range, frame->colorspace, sum);
        if (!*hold)
            *hold = av_frame_clone(frame);
        av_frame_unref(frame);
        (*count)++;
    }
    return ret;
}

int main(int argc, char **argv)
{
    av_assert0(argc == 6 || argc == 8);
    const AVCodec *decoder = avcodec_find_decoder_by_name(argv[1]);
    AVFormatContext *input = NULL;
    AVCodecContext *ctx;
    AVPacket *pkt = av_packet_alloc(), *first = av_packet_alloc(), *inter = av_packet_alloc();
    AVFrame *frame = av_frame_alloc(), *hold = NULL;
    Trace trace = { .fail_at = atoi(argv[3]), .reject_format = atoi(argv[5]) };
    if (argc == 8) {
        trace.inverted = atoi(argv[6]);
        trace.output = fopen(argv[7], "wb");
        av_assert0(trace.output);
    }
    unsigned count = 0, packet = 0;
    int ret, drain, seek_mode = atoi(argv[4]);
    av_assert0(decoder && pkt && first && inter && frame);
    const AVCodec *preferred = avcodec_find_decoder(AV_CODEC_ID_VP8);
    const void *formats;
    int format_count;
    av_assert0(preferred && !strcmp(preferred->name, "vp8"));
    av_assert0(!avcodec_get_supported_config(NULL, decoder, AV_CODEC_CONFIG_PIX_FORMAT,
                                              0, &formats, &format_count));
    printf("registry default=%s formats=%s/%d\n", preferred->name, formats ? "listed" : "unlisted", format_count);
    av_assert0(avformat_open_input(&input, argv[2], av_find_input_format("ivf"), NULL) >= 0);
    ctx = avcodec_alloc_context3(decoder);
    av_assert0(ctx);
    av_assert0(avcodec_parameters_to_context(ctx, input->streams[0]->codecpar) == 0);
    ctx->thread_count = 1;
    ctx->get_buffer2 = allocate;
    ctx->get_format = get_format;
    ctx->opaque = &trace;
    av_assert0(avcodec_open2(ctx, decoder, NULL) == 0);
    while (av_read_frame(input, pkt) == 0) {
        if (!packet)
            av_assert0(av_packet_ref(first, pkt) == 0);
        if (!inter->size && pkt->size && (pkt->data[0] & 1))
            av_assert0(av_packet_ref(inter, pkt) == 0);
        printf("\npacket%u", packet++);
        ret = avcodec_send_packet(ctx, pkt);
        av_packet_unref(pkt);
        printf(" sent%d", ret);
        ret = receive(ctx, frame, &hold, &count);
        printf(" receive%d", ret);
    }
    printf("\ndrain sent%d", avcodec_send_packet(ctx, NULL));
    drain = receive(ctx, frame, &hold, &count);
    printf(" receive%d repeat%d", drain, avcodec_send_packet(ctx, NULL));
    av_assert0(drain == AVERROR_EOF);
    uint32_t kept = hold ? pixels(hold, NULL) : 0;
    if (seek_mode) {
        printf("\nflush");
        avcodec_flush_buffers(ctx);
        av_assert0(!hold || pixels(hold, NULL) == kept);
        if (inter->size) {
            ret = avcodec_send_packet(ctx, inter);
            printf(" inter%d", ret);
            ret = receive(ctx, frame, &hold, &count);
            printf(" receive%d", ret);
        }
        ret = avcodec_send_packet(ctx, first);
        printf(" key%d", ret);
        ret = receive(ctx, frame, &hold, &count);
        printf(" receive%d", ret);
    }
    printf("\nclose");
    avcodec_free_context(&ctx);
    avformat_close_input(&input);
    av_assert0(!hold || pixels(hold, NULL) == kept);
    printf(" retained%"PRIx32" frames%u\nhold", kept, count);
    av_frame_free(&hold);
    av_frame_free(&frame);
    av_packet_free(&pkt);
    av_packet_free(&first);
    av_packet_free(&inter);
    printf(" allocated%d released%d\n", trace.allocated, trace.released);
    av_assert0(trace.released == trace.allocated - (trace.fail_at > 0 && trace.allocated >= trace.fail_at));
    if (trace.output)
        av_assert0(!fclose(trace.output));
    return 0;
}
