/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aom_grain.h>

#ifndef VIVE_AOM_STRIPE_ABI
#define VIVE_AOM_STRIPE_ABI

typedef struct FFViveAomStripe {
    AVFrame *out;
    const AVFrame *in;
    const AVFilmGrainParams *params;
    const uint8_t *scaling, *grain;
    size_t table_stride, grain_stride;
    unsigned depth;
} FFViveAomStripe;

typedef struct FFViveAomSpan {
    uint8_t *data;
    size_t size, first;
} FFViveAomSpan;

/* A frame's data pointer addresses its first displayed row even when its
 * subsequent rows precede it in memory. Each span includes its last pixel. */
static FFViveAomSpan ff_vive_aom_span(uint8_t *first, ptrdiff_t pitch,
                                       size_t width_bytes, size_t rows)
{
    ptrdiff_t last = (ptrdiff_t)(rows - 1) * pitch;
    size_t before = last < 0 ? -last : 0;
    return (FFViveAomSpan){ first - before, width_bytes + (last < 0 ? -last : last), before };
}

static int ff_vive_aom_overlaps(FFViveAomSpan a, FFViveAomSpan b)
{
    uintptr_t pa = (uintptr_t)a.data, pb = (uintptr_t)b.data;
    return a.size && b.size && pa < pb + b.size && pb < pa + a.size;
}

/* Overlapping input and output rows must share a single mutable view.
 * The input offset preserves its original position inside that view. */
static void ff_vive_aom_join(FFViveAomSpan *dst, FFViveAomSpan in)
{
    if (ff_vive_aom_overlaps(*dst, in)) {
        uintptr_t a = (uintptr_t)dst->data, b = (uintptr_t)in.data;
        uintptr_t lo = FFMIN(a, b), hi = FFMAX(a + dst->size, b + in.size);
        dst->first += a - lo;
        dst->data = (uint8_t *)lo;
        dst->size = hi - lo;
    }
}

static void ff_vive_aom_borrow(FFViveAomSpan *in, FFViveAomSpan dst)
{
    if (ff_vive_aom_overlaps(*in, dst)) {
        in->first += (uintptr_t)in->data - (uintptr_t)dst.data;
        in->data = NULL;
        in->size = 0;
    }
}

bool ff_vive_aom_pad_luma(uint64_t job, uint64_t row, uint64_t width, uint64_t height, uint64_t sy)
{
    const FFViveAomStripe *s = (void *)(uintptr_t)job;
    ptrdiff_t pitch = s->in->linesize[0], step = pitch * (1 << sy);
    uint8_t *first = s->in->data[0] + (ptrdiff_t)(row * 32) * pitch;
    FFViveAomSpan luma = ff_vive_aom_span(first, step, (width + 1) * (1 + (s->depth > 8)), height);
    return vive_aom_grain_edge(luma.data, luma.size, luma.first, step, width, height, s->depth, HAVE_BIGENDIAN);
}

bool ff_vive_aom_grain_plane(uint64_t job, uint64_t plane, uint64_t table, uint64_t row,
                             uint64_t width, uint64_t height, uint64_t sx, uint64_t sy)
{
    const FFViveAomStripe *s = (void *)(uintptr_t)job;
    const AVFilmGrainAOMParams *a = &s->params->codec.aom;
    const size_t unit = 1 + (s->depth > 8);
    const ptrdiff_t row_start = row * 32;
    const ptrdiff_t luma_pitch = s->in->linesize[0];
    /* The original row ABI uses the output luma pitch for a luma worker and
     * the input U pitch for both chroma workers. Each stripe's origins still
     * derive from its own frame's base pointers. */
    const ptrdiff_t pitch = plane ? s->in->linesize[1] : s->out->linesize[0];
    const ptrdiff_t output_offset = row_start * s->out->linesize[plane ? 1 : 0] >> sy;
    const ptrdiff_t source_offset = plane ? output_offset : row_start * luma_pitch;
    FFViveAomSpan dst = ff_vive_aom_span(s->out->data[plane] + output_offset, pitch, width * unit, height);
    FFViveAomSpan src = ff_vive_aom_span(s->in->data[plane] + source_offset, pitch, width * unit, height);
    FFViveAomSpan luma = {0};
    if (plane)
        luma = ff_vive_aom_span(s->in->data[0] + row_start * luma_pitch, luma_pitch,
                                (width << sx) * unit, ((height - 1) << sy) + 1);
    ff_vive_aom_join(&dst, src);
    ff_vive_aom_join(&dst, luma);
    ff_vive_aom_join(&dst, src);
    ff_vive_aom_borrow(&src, dst);
    ff_vive_aom_borrow(&luma, dst);
    return vive_aom_grain_row(src.data, src.size, dst.data, dst.size, luma.data, luma.size,
                              s->scaling + table * s->table_stride, 1U << s->depth,
                              s->grain + plane * s->grain_stride, GRAIN_HEIGHT * GRAIN_WIDTH * unit,
                              src.first, dst.first, luma.first, pitch, luma_pitch, width, height, row,
                              plane, sx, sy, s->depth, HAVE_BIGENDIAN, s->params->seed, a->overlap_flag,
                              a->limit_output_range, s->out->colorspace == AVCOL_SPC_RGB,
                              a->chroma_scaling_from_luma, plane ? (int64_t)a->uv_mult[plane - 1] : 0,
                              plane ? (int64_t)a->uv_mult_luma[plane - 1] : 0,
                              plane ? (int64_t)a->uv_offset[plane - 1] : 0, a->scaling_shift);
}
#endif

static av_always_inline void FUNC(apply_grain_row)(AVFrame *out, const AVFrame *in, int sx, int sy,
                                    const uint8_t scaling[3][SCALING_SIZE],
                                    const entry grain[3][GRAIN_HEIGHT + 1][GRAIN_WIDTH],
                                    const AVFilmGrainParams *params, int row HBD_DECL)
{
    const AVFilmGrainAOMParams *a = &params->codec.aom;
    FFViveAomStripe work = { out, in, params, &scaling[0][0], (const uint8_t *)grain,
                             sizeof(scaling[0]), sizeof(grain[0]), bitdepth };
    av_assert0(vive_aom_grain_stripe((uintptr_t)&work, out->width, out->height, row, sx, sy,
                                    a->num_y_points, a->num_uv_points[0], a->num_uv_points[1],
                                    a->chroma_scaling_from_luma));
}
