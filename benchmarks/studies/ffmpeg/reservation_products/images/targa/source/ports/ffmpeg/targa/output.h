/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tga_view.h"

typedef struct {
    AVCodecContext *ctx;
    AVFrame *frame;
    AVPacket *packet;
    int *got;
    VivePlaneView planes[3];
} TgaDecode;

static inline bool tga_packet_readable(const AVPacket *pkt)
{
    if (!pkt->buf)
        return true;
    const size_t at = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
    return at <= pkt->buf->size && (size_t)pkt->size <= pkt->buf->size - at;
}

static inline bool tga_get_frame(uint64_t job, uint64_t *code)
{
    TgaDecode *s = (TgaDecode *)(uintptr_t)job;
    int ret = ff_get_buffer(s->ctx, s->frame, 0);
    return ret >= 0 || tga_error(ret, code);
}

static inline bool tga_output_plane(uint64_t job, uint64_t index, uint64_t width, uint64_t rows)
{
    TgaDecode *s = (TgaDecode *)(uintptr_t)job;
    VivePlaneView *v = &s->planes[index];
    if (!ff_vive_project_plane(v, s->frame, index, width, rows, VIVE_PLANE_WRITE) ||
        !tga_disjoint(v, s->packet->data, s->packet->size))
        return false;
    for (unsigned i = 0; i < index; ++i) {
        VivePlaneView *p = &s->planes[i];
        uintptr_t base = FFMIN(v->low, p->low);
        uint64_t relation;
        if (!vive_byte_rows_relation(v->low - base, v->width, v->rows, FFABS((int64_t)v->stride),
                                     p->low - base, p->width, p->rows, FFABS((int64_t)p->stride), &relation)
            || relation == 2)
            return false;
    }
    return true;
}

static inline bool tga_writable(uint64_t job, uint64_t planes, uint64_t *reason)
{
    TgaDecode *s = (TgaDecode *)(uintptr_t)job;
    if (av_frame_is_writable(s->frame))
        return true;
    int ret = av_frame_make_writable(s->frame);
    if (ret < 0)
        return tga_error(ret, reason);
    for (unsigned i = 0; i < planes; ++i)
        if (!tga_output_plane(job, i, s->planes[i].width, s->planes[i].rows))
            return tga_error(AVERROR_INVALIDDATA, reason);
    return true;
}

static inline bool tga_publish_frame(uint64_t job)
{
    TgaDecode *s = (TgaDecode *)(uintptr_t)job;
    *s->got = 1;
    return true;
}

static inline bool tga_discard_frame(uint64_t job)
{
    av_frame_unref(((TgaDecode *)(uintptr_t)job)->frame);
    return true;
}
