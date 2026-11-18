/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_pixel_dsp.h"

static void vp9_predict_intra(uint8_t *dst, ptrdiff_t pitch, const uint8_t *left, const uint8_t *top,
                              unsigned n, unsigned bpp, unsigned mode)
{
    const int bytes = 1 + (bpp > 8);
    const int corner = (mode >= DIAG_DOWN_RIGHT_PRED && mode <= HOR_DOWN_PRED) || mode == TM_VP8_PRED;
    const int extra = n == 4 && (mode == DIAG_DOWN_LEFT_PRED || mode == VERT_LEFT_PRED);
    const int uses_top = mode != HOR_PRED && mode != HOR_UP_PRED && mode != LEFT_DC_PRED && mode <= TOP_DC_PRED;
    const int uses_left = mode == HOR_PRED || mode == DC_PRED || corner || mode == HOR_UP_PRED || mode == LEFT_DC_PRED;
    const ptrdiff_t last = (n - 1) * pitch, low = FFMIN(0, last);
    av_assert0(vive_vp9_intra_predict(corner ? top - bytes : top, uses_top ? (n * (1 + extra) + corner) * bytes : 0,
               left, uses_left ? n * bytes : 0, dst + low, FFMAX(0, last) - low + n * bytes,
               -low, pitch, corner * bytes, n, bpp, HAVE_BIGENDIAN, mode));
}

#define VP9_PRED(b, n, m) \
static void vp9_pred_##b##_##n##_##m(uint8_t *d, ptrdiff_t s, const uint8_t *l, const uint8_t *t) \
{ vp9_predict_intra(d, s, l, t, n, b, m); }
#define VP9_PRED_MODES(b,n,F) \
    F(b,n,0) F(b,n,1) F(b,n,2) F(b,n,3) F(b,n,4) F(b,n,5) F(b,n,6) F(b,n,7) \
    F(b,n,8) F(b,n,9) F(b,n,10) F(b,n,11) F(b,n,12) F(b,n,13) F(b,n,14)
#define VP9_PRED_DEPTH(b) VP9_PRED_MODES(b,4,VP9_PRED) VP9_PRED_MODES(b,8,VP9_PRED) \
    VP9_PRED_MODES(b,16,VP9_PRED) VP9_PRED_MODES(b,32,VP9_PRED)
VP9_PRED_DEPTH(8) VP9_PRED_DEPTH(10) VP9_PRED_DEPTH(12)
#undef VP9_PRED
#undef VP9_PRED_DEPTH
#define VP9_PRED_POINTER(b,n,m) vp9_pred_##b##_##n##_##m,
#define VP9_PRED_SIZE(b,n) { VP9_PRED_MODES(b,n,VP9_PRED_POINTER) }
#define VP9_PRED_TABLE(b) { VP9_PRED_SIZE(b,4), VP9_PRED_SIZE(b,8), VP9_PRED_SIZE(b,16), VP9_PRED_SIZE(b,32) }
static void vp9_install_intra(VP9DSPContext *dsp, int bpp)
{
    static void (*const tables[3][4][N_INTRA_PRED_MODES])(uint8_t *, ptrdiff_t, const uint8_t *, const uint8_t *)
        = { VP9_PRED_TABLE(8), VP9_PRED_TABLE(10), VP9_PRED_TABLE(12) };
    memcpy(dsp->intra_pred, tables[(bpp - 8) / 2], sizeof(dsp->intra_pred));
}
#undef VP9_PRED_MODES
#undef VP9_PRED_POINTER
#undef VP9_PRED_SIZE
#undef VP9_PRED_TABLE
