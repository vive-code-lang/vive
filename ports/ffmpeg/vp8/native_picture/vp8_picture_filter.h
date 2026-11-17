/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP8_PICTURE_FILTER_H
#define VIVE_VP8_PICTURE_FILTER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vp8_native_filter_strength(const uint8_t *, size_t, const uint8_t *, size_t,
                                    const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                                    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                    uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp8_native_filter_plane(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp8_native_idct_block(uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp8_native_idct_plane(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t);

typedef struct ViveVP8PlaneSpan {
    uint8_t *data;
    size_t length, origin;
} ViveVP8PlaneSpan;

/* Include the neighbors actually read by the filter, for either stride sign. */
static inline ViveVP8PlaneSpan vive_vp8_plane_span(uint8_t *dst, ptrdiff_t stride,
                                                  int side, int left, int top)
{
    ptrdiff_t first = -top * stride, last = (side - 1) * stride;
    ptrdiff_t lo = FFMIN(first, last) - left, hi = FFMAX(first, last) + side;
    return (ViveVP8PlaneSpan){ dst + lo, hi - lo, -lo };
}

static inline void vive_vp8_picture_strength(const VP8Context *s, const VP8Macroblock *mb,
                                            VP8FilterStrength *f)
{
    uint64_t level, interior, inner;
    av_assert0(vive_vp8_native_filter_strength(
        (const uint8_t *)s->segmentation.filter_level, sizeof(s->segmentation.filter_level),
        (const uint8_t *)s->lf_delta.mode, sizeof(s->lf_delta.mode),
        (const uint8_t *)s->lf_delta.ref, sizeof(s->lf_delta.ref), s->filter.level,
        s->filter.sharpness, s->segmentation.enabled, s->segmentation.absolute_vals,
        s->lf_delta.enabled, mb->segment, mb->mode, mb->ref_frame, mb->skip,
        &level, &interior, &inner));
    f->filter_level = level;
    f->inner_limit = interior;
    f->inner_filter = inner;
}

static inline void vive_vp8_picture_filter(const VP8Context *s, uint8_t *const dst[3],
                                          const VP8FilterStrength *f, int mx, int my)
{
    if (!f->filter_level)
        return;
    for (int plane = 0; plane < (s->filter.simple ? 1 : 3); plane++) {
        int side = plane ? 8 : 16;
        ptrdiff_t stride = plane ? s->uvlinesize : s->linesize;
        int halo = s->filter.simple ? 2 : 4;
        ViveVP8PlaneSpan span = vive_vp8_plane_span(dst[plane], stride, side,
                                                  mx ? halo : 0, my ? halo : 0);
        av_assert0(vive_vp8_native_filter_plane(span.data, span.length, span.origin,
                       stride, side, mx, my, f->filter_level, f->inner_limit,
                       s->keyframe, s->filter.simple, f->inner_filter));
    }
}

static inline void vive_vp8_picture_idct4(uint8_t *dst, ptrdiff_t stride,
                                         int16_t coeff[16], unsigned nnz)
{
    ViveVP8PlaneSpan span = vive_vp8_plane_span(dst, stride, 4, 0, 0);
    av_assert0(vive_vp8_native_idct_block(span.data, span.length, (uint8_t *)coeff,
                                         16 * sizeof(*coeff), span.origin, stride, nnz, HAVE_BIGENDIAN));
}

static inline void vive_vp8_picture_idct(const VP8Context *s, VP8ThreadData *td,
                                        uint8_t *const dst[3], const VP8Macroblock *mb)
{
    /* Intra4 luma has already consumed each residual directly after predicting its block. */
    for (int plane = mb->mode == MODE_I4x4; plane < 3; plane++) {
        int row = plane ? plane + 3 : 0, across = plane ? 2 : 4;
        ptrdiff_t stride = plane ? s->uvlinesize : s->linesize;
        ViveVP8PlaneSpan span = vive_vp8_plane_span(dst[plane], stride, 4 * across, 0, 0);
        size_t cells = across * across;
        av_assert0(vive_vp8_native_idct_plane(span.data, span.length,
                       (uint8_t *)td->block[row], cells * sizeof(td->block[0][0]),
                       td->non_zero_count_cache[row], cells, span.origin, stride, across, HAVE_BIGENDIAN));
    }
}
#endif
