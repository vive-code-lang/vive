/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "span.h"
#include "pixels_api.h"

/* The interpolated plane exposes exactly one additional column or row when
 * the corresponding half-pixel projection needs it. */
static inline int me_sad_score(const uint8_t *a, const uint8_t *b, ptrdiff_t stride,
                               int w, int h, int mode)
{
    MePixelSpan p = me_pixel_span(a, stride, w, h);
    MePixelSpan q = me_pixel_span(b, stride, w + (mode == 1 || mode >= 3), h + (mode >= 2));
    uint64_t result;
    vive_me_sad(p.data, p.bytes, q.data, q.bytes, p.origin, q.origin, stride, w, h, mode, &result);
    return (int32_t)result;
}

#define ME_SAD(name, w, mode) \
static int name(ME_CMP_ARGS) { return me_sad_score(a, b, stride, w, h, mode); }
ME_SAD(pix_abs8_c,      8, 0)
ME_SAD(pix_abs8_x2_c,   8, 1)
ME_SAD(pix_abs8_y2_c,   8, 2)
ME_SAD(pix_abs8_xy2_c,  8, 3)
ME_SAD(pix_abs16_c,    16, 0)
ME_SAD(pix_abs16_x2_c, 16, 1)
ME_SAD(pix_abs16_y2_c, 16, 2)
ME_SAD(pix_abs16_xy2_c,16, 3)
#if ARCH_X86 && HAVE_X86ASM
ME_SAD(me_xy_approx8,   8, 4)
ME_SAD(me_xy_approx16, 16, 4)
#endif
#undef ME_SAD

#define ME_SCORE(name, worker, w) \
static int name(ME_CMP_ARGS) \
{ \
    MePixelSpan p = me_pixel_span(a, stride, w, h); \
    MePixelSpan q = me_pixel_span(b, stride, w, h); \
    uint64_t result; \
    worker(p.data, p.bytes, q.data, q.bytes, p.origin, stride, w, h, &result); \
    return (int32_t)result; \
}
ME_SCORE(sse4_c, vive_me_sse, 4)
ME_SCORE(sse8_c, vive_me_sse, 8)
ME_SCORE(sse16_c, vive_me_sse, 16)
ME_SCORE(pix_median_abs8_c, vive_me_median_sad, 8)
ME_SCORE(pix_median_abs16_c, vive_me_median_sad, 16)
#undef ME_SCORE

static inline int me_noise(ME_CMP_ARGS, int width)
{
    MePixelSpan p = me_pixel_span(a, stride, width, h);
    MePixelSpan q = me_pixel_span(b, stride, width, h);
    int weight = ctx ? ctx->c.avctx->nsse_weight : 8;
    uint64_t result;
    vive_me_nsse(p.data, p.bytes, q.data, q.bytes, p.origin, stride, width, h, weight, &result);
    return (int32_t)result;
}
static int nsse8_c(ME_CMP_ARGS) { return me_noise(ctx, a, b, stride, h, 8); }
static int nsse16_c(ME_CMP_ARGS) { return me_noise(ctx, a, b, stride, h, 16); }

#define ME_VERTICAL(name, w, intra, squared, approx) \
static int name(ME_CMP_ARGS) \
{ \
    MePixelSpan p = me_pixel_span(a, stride, w, h); \
    MePixelSpan q = me_pixel_span(intra ? a : b, stride, w, h); \
    uint64_t result; \
    vive_me_vertical(p.data, p.bytes, q.data, q.bytes, p.origin, stride, w, h, \
                     intra, squared, approx, &result); \
    return (int32_t)result; \
}
ME_VERTICAL(vsad8_c,         8, 0, 0, 0)
ME_VERTICAL(vsad16_c,       16, 0, 0, 0)
ME_VERTICAL(vsad_intra8_c,   8, 1, 0, 0)
ME_VERTICAL(vsad_intra16_c, 16, 1, 0, 0)
ME_VERTICAL(vsse8_c,         8, 0, 1, 0)
ME_VERTICAL(vsse16_c,       16, 0, 1, 0)
ME_VERTICAL(vsse_intra8_c,   8, 1, 1, 0)
ME_VERTICAL(vsse_intra16_c, 16, 1, 1, 0)
#if ARCH_X86 && HAVE_X86ASM
ME_VERTICAL(me_vsad_approx8,  8, 0, 0, 1)
ME_VERTICAL(me_vsad_approx16,16, 0, 0, 1)
#endif
#undef ME_VERTICAL
