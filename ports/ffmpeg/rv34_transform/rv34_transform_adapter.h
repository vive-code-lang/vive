/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_RV34_TRANSFORM_LOCAL
#include VIVE_RV34_TRANSFORM_LOCAL
#else
#include "rv34_transform.h"
#endif

typedef struct ViveTransformPixels {
    uint8_t *base;
    size_t size, origin;
} ViveTransformPixels;

static inline ViveTransformPixels ff_vive_transform_pixels(uint8_t *first, ptrdiff_t stride)
{
    ptrdiff_t last = 3 * stride;
    size_t origin = last < 0 ? -last : 0;
    return (ViveTransformPixels){ first - origin, (last < 0 ? -last : last) + 4, origin };
}

static inline void rv34_inv_transform_noround_c(int16_t *block)
{
    uint8_t scratch[64];
    av_assert0(vive_rv34_inverse((uint8_t *)block, 32, scratch, sizeof(scratch), HAVE_BIGENDIAN));
}

static inline void rv34_inv_transform_dc_noround_c(int16_t *block)
{
    av_assert0(vive_rv34_inverse_dc((uint8_t *)block, 32, HAVE_BIGENDIAN));
}

static inline void rv34_idct_add_c(uint8_t *dst, ptrdiff_t stride, int16_t *block)
{
    uint8_t scratch[64];
    ViveTransformPixels p = ff_vive_transform_pixels(dst, stride);
    av_assert0(vive_rv34_add(p.base, p.size, (uint8_t *)block, 32, scratch, sizeof(scratch),
                             p.origin, stride, HAVE_BIGENDIAN));
}

static inline void rv34_idct_dc_add_c(uint8_t *dst, ptrdiff_t stride, int dc)
{
    ViveTransformPixels p = ff_vive_transform_pixels(dst, stride);
    av_assert0(vive_rv34_add_dc(p.base, p.size, p.origin, stride, dc));
}

static inline void svq3_luma_dc_dequant_idct_c(int16_t *output, int16_t *input, int qp)
{
    uint8_t scratch[64];
    av_assert0(vive_svq3_luma_dc((uint8_t *)input, 32, (uint8_t *)output, 512, scratch,
                                 sizeof(scratch), qp, HAVE_BIGENDIAN));
}

static inline void svq3_add_idct_c(uint8_t *dst, int16_t *block, int stride, int qp, int dc)
{
    uint8_t scratch[64];
    ViveTransformPixels p = ff_vive_transform_pixels(dst, stride);
    av_assert0(vive_svq3_add(p.base, p.size, (uint8_t *)block, 32, scratch, sizeof(scratch),
                             p.origin, stride, qp, dc, HAVE_BIGENDIAN));
}
