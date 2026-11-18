/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_loop_filter.h"

typedef struct VP9FilterJob {
    const VP9Context *s;
    uint8_t *dst[3];
    ptrdiff_t pitch[3];
} VP9FilterJob;

bool ff_vive_vp9_filter_edge(uint64_t handle, uint64_t plane, uint64_t dir, uint64_t x, uint64_t y,
                             uint64_t kernel, uint64_t edge, uint64_t interior, uint64_t variance)
{
    const VP9FilterJob *job = (const VP9FilterJob *)(uintptr_t)handle;
    const VP9DSPContext *dsp = &job->s->dsp;
    const ptrdiff_t pitch = job->pitch[plane];
    uint8_t *dst = job->dst[plane] + (ptrdiff_t)y * pitch + x * job->s->bytesperpixel;
    if (kernel < 3)
        dsp->loop_filter_8[kernel][dir](dst, pitch, edge, interior, variance);
    else if (kernel == 3)
        dsp->loop_filter_16[dir](dst, pitch, edge, interior, variance);
    else
        dsp->loop_filter_mix2[(kernel - 4) >> 1][kernel & 1][dir](dst, pitch, edge, interior, variance);
    return true;
}

void ff_vp9_loopfilter_sb(AVCodecContext *avctx, VP9Filter *filter,
                          int row, int col, ptrdiff_t yoff, ptrdiff_t uvoff)
{
    const VP9Context *s = avctx->priv_data;
    const AVFrame *f = s->s.frames[CUR_FRAME].tf.f;
    VP9FilterJob job = { s, { f->data[0] + yoff, f->data[1] + uvoff, f->data[2] + uvoff },
                         { f->linesize[0], f->linesize[1], f->linesize[1] } };
    for (unsigned p = 0; p < 3; p++) {
        const unsigned sx = p ? s->ss_h : 0, sy = p ? s->ss_v : 0;
        av_assert0(vive_vp9_filter_plane(filter->level, sizeof(filter->level),
                   (const uint8_t *)filter->mask[sx | sy], sizeof(filter->mask[0]),
                   s->filter_lut.lim_lut, sizeof(s->filter_lut.lim_lut),
                   s->filter_lut.mblim_lut, sizeof(s->filter_lut.mblim_lut),
                   (uintptr_t)&job, p, sx, sy, row, col));
    }
}
