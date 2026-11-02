/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_TGA_CINEWAVE_HOST
#include VIVE_TGA_CINEWAVE_BODY
#include "tga_output.h"

static inline bool ff_y216_line(uint64_t job, uint64_t plane, uint64_t y, uint64_t at, uint64_t span, uint64_t w)
{
    TgaDecode *s = (TgaDecode *)(uintptr_t)job;
    VivePlaneView *v = &s->planes[plane];
    return vive_tga_y216_plane(s->packet->data + at, span, v->top + (int64_t)y * v->stride, v->width,
                               w, plane, HAVE_BIGENDIAN);
}
static int y216_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *packet)
{
    if (!tga_packet_readable(packet))
        return AVERROR_INVALIDDATA;
    TgaDecode s = { .ctx = ctx, .frame = frame, .packet = packet, .got = got };
    uint64_t code;
    return vive_tga_y216_frame((uintptr_t)&s, ctx->width, ctx->height, packet->size, AVERROR(EINVAL), AVERROR_INVALIDDATA, &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
