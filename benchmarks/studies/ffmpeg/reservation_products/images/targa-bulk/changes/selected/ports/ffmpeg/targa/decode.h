/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_TGA_DECODER_HOST
#include VIVE_TGA_DECODE_BODY
#include "tga_output.h"

static inline bool ff_tga_dimensions(uint64_t job, uint64_t w, uint64_t h, uint64_t mode, uint64_t *reason)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_NONE, AV_PIX_FMT_GRAY8, AV_PIX_FMT_PAL8, AV_PIX_FMT_RGB555LE, AV_PIX_FMT_BGR24, AV_PIX_FMT_BGRA
    };
    TgaDecode *s = (TgaDecode *)(uintptr_t)job;
    s->ctx->pix_fmt = formats[mode];
    int ret = ff_set_dimensions(s->ctx, w, h);
    return ret >= 0 || tga_error(ret, reason);
}
static inline bool ff_tga_frame_palette(uint64_t job, uint64_t at, uint64_t first, uint64_t count, uint64_t unit)
{
    TgaDecode *s = (TgaDecode *)(uintptr_t)job;
    return vive_tga_read_palette(s->packet->data + at, s->packet->size - at, s->planes[1].top, s->planes[1].width,
                                 first, count, unit, HAVE_BIGENDIAN);
}
/* The checked rectangle operation validates both grids before writing. A payload in the
 * padding between output rows falls back to the individual active row borrows. */
static inline bool ff_tga_raw_rows(uint64_t job, uint64_t at, uint64_t top)
{
    TgaDecode *s = (TgaDecode *)(uintptr_t)job;
    const VivePlaneView *v = &s->planes[0];
    const int64_t pitch = v->stride;
    const size_t span = (v->rows - 1) * FFABS(pitch) + v->width;
    const uint8_t *first = top ? v->top : v->top + (int64_t)(v->rows - 1) * pitch;
    return vive_byte_blit_rows(s->packet->data + at, v->rows * v->width, (uint8_t *)v->low, span,
                               0, v->width, (uintptr_t)first - v->low, top ? pitch : -pitch,
                               v->width, v->rows);
}
static inline bool ff_tga_frame_row(uint64_t job, uint64_t y, uint64_t at, uint64_t rem, uint64_t rep, uint64_t seed,
                                    uint64_t unit, uint64_t packed, uint64_t right, uint64_t *next, uint64_t *left,
                                    uint64_t *kind, uint64_t *sample)
{
    TgaDecode *s = (TgaDecode *)(uintptr_t)job;
    VivePlaneView *v = &s->planes[0];
    return vive_tga_unpack_row(s->packet->data, s->packet->size, v->top + (int64_t)y * v->stride, v->width,
                               at, rem, rep, seed, unit, packed, right, next, left, kind, sample);
}
static int decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *packet)
{
    if (!tga_packet_readable(packet))
        return AVERROR_INVALIDDATA;
    TgaDecode s = { .ctx = ctx, .frame = frame, .packet = packet, .got = got };
    uint64_t code;
    int ret = vive_tga_decode_frame((uintptr_t)&s, packet->data, packet->size, AVERROR_INVALIDDATA, &code)
            ? (int)(int64_t)code : AVERROR_BUG;
    if (*got)
        frame->pict_type = AV_PICTURE_TYPE_I;
    return ret;
}
