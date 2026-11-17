/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_TGA_Y216
#include VIVE_TGA_Y216_BODY
#include "tga_frame.h"

static inline bool ff_y216_short(uint64_t h)
{
    av_log(((TgaFrame *)(uintptr_t)h)->ctx, AV_LOG_ERROR, "Insufficient input data.\n");
    return true;
}
static inline bool ff_y216_acquire(uint64_t h, uint64_t *err) { return tga_get((void *)(uintptr_t)h, err); }
static inline bool ff_y216_publish(uint64_t h) { return tga_publish((void *)(uintptr_t)h); }
static inline bool ff_y216_discard(uint64_t h) { return tga_discard((void *)(uintptr_t)h); }

static inline bool ff_y216_bind(uint64_t h, uint64_t pairs, uint64_t rows)
{
    TgaFrame *j = (void *)(uintptr_t)h;
    uint64_t widths[] = {4 * pairs, 2 * pairs, 2 * pairs};
    return ff_vive_bind_decoder_planes(j->frame, j->pkt, j->available, widths, rows,
                                       vive_tga_writable, vive_tga_disjoint) >= 0;
}

static inline bool ff_y216_row(uint64_t h, uint64_t y, uint64_t at, uint64_t pairs)
{
    TgaFrame *j = (void *)(uintptr_t)h;
    AVFrame *f = j->frame;
    return vive_tga_y216_row(j->pkt->data + at, 8 * pairs,
           f->data[0] + (int64_t)y * f->linesize[0], 4 * pairs,
           f->data[1] + (int64_t)y * f->linesize[1], 2 * pairs,
           f->data[2] + (int64_t)y * f->linesize[2], 2 * pairs, pairs, HAVE_BIGENDIAN);
}

static int y216_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    TgaFrame j = {ctx, pkt, frame, got, ff_vive_packet_available(pkt)};
    uint64_t err;
    if ((size_t)pkt->size > j.available)
        return AVERROR_INVALIDDATA;
    if (!vive_tga_y216_frame((uintptr_t)&j, pkt->size, ctx->width, ctx->height, AVERROR(EINVAL),
                             AVERROR_INVALIDDATA, &err))
        return AVERROR_BUG;
    return err ? (int)(int64_t)err : pkt->size;
}
