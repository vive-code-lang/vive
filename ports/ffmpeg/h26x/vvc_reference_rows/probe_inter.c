/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/vvc/inter.c"

int probe_copied_row(VVCLocalContext *lc, VVCFrameContext *fc, const VVCRefPic *ref,
                     const Mv *motion, int y0, int h);
int probe_copied_row(VVCLocalContext *lc, VVCFrameContext *fc, const VVCRefPic *ref,
                     const Mv *motion, int y0, int h)
{
    static uint8_t pixels[512][64];
    const uint8_t *src = pixels[0];
    ptrdiff_t stride = sizeof(pixels[0]);
    int x, y, dx, dy, rows = 0;
    for (int line = 0; line < FF_ARRAY_ELEMS(pixels); line++)
        memset(pixels[line], line % 251, sizeof(pixels[line]));
    ff_videodsp_init(&fc->vdsp, 8);
    scaled_ref_pos_and_step(lc, ref, motion, 0, y0, 0, &x, &y, &dx, &dy);
    /* A left-edge block forces a copy. Each physical source row carries its own index. */
    emulated_edge_scaled(lc, &src, &stride, &rows, ref->ref, x, y, dx, dy, 16, h, 0);
    return src[(rows + LUMA_EXTRA_AFTER - 1) * stride];
}
