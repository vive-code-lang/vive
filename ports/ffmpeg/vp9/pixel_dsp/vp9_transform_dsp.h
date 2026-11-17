/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_pixel_dsp.h"

static void vp9_add_transform(uint8_t *dst, ptrdiff_t pitch, int16_t *block, int eob,
                              unsigned depth, unsigned shape, unsigned kind)
{
    const unsigned n = shape == 4 ? 4 : 4 << shape, bytes = 1 + (depth > 8), coefficient = 2 * bytes;
    const ptrdiff_t last = (n - 1) * pitch, low = FFMIN(0, last);
    uint8_t temp[32 * 32 * 4], line[32 * 4];
    av_assert0(vive_vp9_inverse_add((uint8_t *)block, n * n * coefficient,
               dst + low, FFMAX(0, last) - low + n * bytes, temp, n * n * coefficient, line, n * coefficient,
               -low, pitch, depth, HAVE_BIGENDIAN, shape, kind, eob));
}

#define VP9_TX(b,s,k) \
static void vp9_tx_##b##_##s##_##k(uint8_t *d, ptrdiff_t pitch, int16_t *block, int eob) \
{ vp9_add_transform(d, pitch, block, eob, b, s, k); }
#define VP9_TX_SHAPE(b,s) VP9_TX(b,s,0) VP9_TX(b,s,1) VP9_TX(b,s,2) VP9_TX(b,s,3)
#define VP9_TX_DEPTH(b) VP9_TX_SHAPE(b,0) VP9_TX_SHAPE(b,1) VP9_TX_SHAPE(b,2) VP9_TX(b,3,0) VP9_TX(b,4,0)
VP9_TX_DEPTH(8) VP9_TX_DEPTH(10) VP9_TX_DEPTH(12)
#undef VP9_TX_DEPTH
#undef VP9_TX_SHAPE
#undef VP9_TX
#define VP9_TX_SHAPE(b,s) { vp9_tx_##b##_##s##_0, vp9_tx_##b##_##s##_1, vp9_tx_##b##_##s##_2, vp9_tx_##b##_##s##_3 }
#define VP9_TX_ALL(b,s) { vp9_tx_##b##_##s##_0, vp9_tx_##b##_##s##_0, vp9_tx_##b##_##s##_0, vp9_tx_##b##_##s##_0 }
#define VP9_TX_TABLE(b) { VP9_TX_SHAPE(b,0), VP9_TX_SHAPE(b,1), VP9_TX_SHAPE(b,2), VP9_TX_ALL(b,3), VP9_TX_ALL(b,4) }
static void vp9_install_transforms(VP9DSPContext *dsp, int bpp)
{
    static void (*const tables[3][5][4])(uint8_t *, ptrdiff_t, int16_t *, int)
        = { VP9_TX_TABLE(8), VP9_TX_TABLE(10), VP9_TX_TABLE(12) };
    memcpy(dsp->itxfm_add, tables[(bpp - 8) / 2], sizeof(dsp->itxfm_add));
}
#undef VP9_TX_SHAPE
#undef VP9_TX_ALL
#undef VP9_TX_TABLE
