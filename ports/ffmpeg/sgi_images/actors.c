/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Exercise the registered SGI decoder with borrowed, interleaved AVFrame planes. */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

enum { W = 11, H = 3, CHANNELS = 3, PITCH = 64, ROWS = CHANNELS * H };
enum Layout { INTERLEAVED, NEGATIVE, OVERLAP, PACKET_ALIAS, NO_MEMORY };

typedef struct {
    enum Layout layout;
    AVPacket *input;
    int allocated, released, touched;
} Owner;

static void release(void *opaque, uint8_t *data)
{
    Owner *owner = opaque;
    if (owner->layout == OVERLAP) {
        for (int i = 0; i < H * PITCH; i++)
            owner->touched |= data[i] != 0xa5;
    }
    owner->released++;
    av_free(data);
}

static int borrow(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    Owner *owner = ctx->opaque;
    if (owner->layout == NO_MEMORY)
        return AVERROR(ENOMEM);
    if (owner->layout == PACKET_ALIAS) {
        frame->buf[0] = av_buffer_ref(owner->input->buf);
    } else {
        uint8_t *bytes = av_malloc(H * PITCH);
        if (!bytes)
            return AVERROR(ENOMEM);
        memset(bytes, 0xa5, H * PITCH);
        frame->buf[0] = av_buffer_create(bytes, H * PITCH, release, owner, 0);
        if (frame->buf[0])
            owner->allocated++;
        else
            av_free(bytes);
    }
    if (!frame->buf[0])
        return AVERROR(ENOMEM);
    for (int p = 0; p < CHANNELS; p++) {
        frame->data[p] = frame->buf[0]->data + (owner->layout == OVERLAP ? 0 : p * W);
        frame->linesize[p] = PITCH;
        if (owner->layout == NEGATIVE) {
            frame->data[p] += (H - 1) * PITCH;
            frame->linesize[p] = -PITCH;
        }
    }
    return 0;
}

static int pixel(int plane, int y, int x)
{
    return 7 + 37 * plane + 5 * y + x;
}

static AVPacket *image(int rle, int short_row)
{
    AVPacket *packet = av_packet_alloc();
    int size = rle ? 512 + ROWS * 8 + 3 : 512 + ROWS * W;
    if (!packet || av_new_packet(packet, size) < 0)
        return NULL;
    uint8_t *p = packet->data;
    memset(p, 0, size);
    AV_WB16(p, 474);
    p[2] = rle;
    p[3] = 1;
    AV_WB16(p + 4, 3);
    AV_WB16(p + 6, W);
    AV_WB16(p + 8, H);
    AV_WB16(p + 10, CHANNELS);
    for (int row = 0; row < ROWS; row++) {
        if (rle) {
            /* All entries share a repeat packet, including its legal terminator. */
            AV_WB32(p + 512 + row * 4, size - 3);
            AV_WB32(p + 512 + (ROWS + row) * 4, short_row && row == ROWS - 1 ? 1 : 3);
        } else {
            for (int x = 0; x < W; x++)
                p[512 + row * W + x] = pixel(row / H, H - row % H - 1, x);
        }
    }
    if (rle) {
        p[size - 3] = W;
        p[size - 2] = 73;
    }
    return packet;
}

static int receive(AVCodecContext *ctx, enum Layout layout, int rle, int short_row, int expected)
{
    static const int channel[] = { 1, 2, 0 };
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = image(rle, short_row);
    Owner *owner = ctx->opaque;
    if (!frame || !packet)
        return 1;
    owner->layout = layout;
    owner->input = packet;
    int status = avcodec_send_packet(ctx, packet);
    if (status >= 0)
        status = avcodec_receive_frame(ctx, frame);
    int bad = status != expected;
    if (layout == PACKET_ALIAS)
        bad |= AV_RB16(packet->data) != 474;
    if (status >= 0) {
        for (int p = 0; p < CHANNELS; p++)
            for (int y = 0; y < H; y++)
                for (int x = 0; x < W; x++)
                    bad |= frame->data[p][y * frame->linesize[p] + x] !=
                           (rle ? 73 : pixel(channel[p], y, x));
    } else {
        bad |= frame->buf[0] != NULL;
    }
    av_frame_free(&frame);
    av_packet_free(&packet);
    owner->input = NULL;
    bad |= owner->allocated != owner->released || owner->touched;
    if (bad)
        fprintf(stderr, "layout %d rle %d short %d status %d expected %d buffers %d/%d touched %d\n",
                layout, rle, short_row, status, expected, owner->allocated, owner->released, owner->touched);
    return bad;
}

static int encode_stride(enum AVPixelFormat fmt, int rle)
{
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_SGI);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *packets[2] = { av_packet_alloc(), av_packet_alloc() };
    AVFrame *frame = av_frame_alloc();
    int bad = 1;
    if (!ctx || !packets[0] || !packets[1] || !frame)
        goto done;
    ctx->width = W;
    ctx->height = H;
    ctx->pix_fmt = fmt;
    ctx->time_base = (AVRational){1, 25};
    if (av_opt_set_int(ctx->priv_data, "rle", rle, 0) < 0 || avcodec_open2(ctx, codec, NULL) < 0)
        goto done;
    for (int negative = 0; negative <= 1; negative++) {
        frame->format = fmt;
        frame->width = W;
        frame->height = H;
        if (av_frame_get_buffer(frame, 32) < 0)
            goto done;
        if (negative) {
            frame->data[0] += (H - 1) * frame->linesize[0];
            frame->linesize[0] = -frame->linesize[0];
        }
        int bytes = fmt == AV_PIX_FMT_GRAY8 ? W : W * 8;
        for (int y = 0; y < H; y++)
            for (int x = 0; x < bytes; x++)
                frame->data[0][y * frame->linesize[0] + x] = 7 + 31 * y + x;
        if (avcodec_send_frame(ctx, frame) < 0 || avcodec_receive_packet(ctx, packets[negative]) < 0)
            goto done;
        av_frame_unref(frame);
    }
    bad = packets[0]->size != packets[1]->size || memcmp(packets[0]->data, packets[1]->data, packets[0]->size);
done:
    if (bad)
        fprintf(stderr, "encoder stride mismatch: format %d rle %d\n", fmt, rle);
    av_frame_free(&frame);
    av_packet_free(&packets[0]);
    av_packet_free(&packets[1]);
    avcodec_free_context(&ctx);
    return bad;
}

int main(void)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_SGI);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    Owner owner = { 0 };
    if (!ctx)
        return 1;
    ctx->thread_count = 1;
    ctx->get_buffer2 = borrow;
    ctx->opaque = &owner;
    if (avcodec_open2(ctx, codec, NULL) < 0)
        return 1;
    int bad = 0;
    for (int rle = 0; rle <= 1; rle++) {
        bad |= receive(ctx, INTERLEAVED, rle, 0, 0);
        bad |= receive(ctx, NEGATIVE, rle, 0, 0);
        bad |= receive(ctx, OVERLAP, rle, 0, AVERROR_INVALIDDATA);
        bad |= receive(ctx, PACKET_ALIAS, rle, 0, AVERROR_INVALIDDATA);
    }
    bad |= receive(ctx, INTERLEAVED, 1, 1, AVERROR_INVALIDDATA);
    bad |= receive(ctx, NO_MEMORY, 0, 0, AVERROR(ENOMEM));
    bad |= receive(ctx, INTERLEAVED, 0, 0, 0);
    avcodec_free_context(&ctx);
    for (int rle = 0; rle <= 1; rle++) {
        bad |= encode_stride(AV_PIX_FMT_GRAY8, rle);
        bad |= encode_stride(AV_PIX_FMT_RGBA64LE, rle);
    }
    if (!bad)
        printf("11 registered frame ownership cases and 4 signed encoder strides passed, %d owned buffers released\n",
               owner.released);
    return bad != 0;
}
