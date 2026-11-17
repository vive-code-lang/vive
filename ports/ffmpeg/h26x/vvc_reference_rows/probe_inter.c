/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/vvc/inter.c"

#include "probe.h"

int probe_copied_pixel(const ProbeBlock *block, int completed_rows)
{
    static uint8_t pixels[512][64];
    const uint8_t *src = pixels[0];
    ptrdiff_t stride = sizeof(pixels[0]);
    int x, y, dx, dy, rows = 0;
    for (int line = 0; line < FF_ARRAY_ELEMS(pixels); line++)
        memset(pixels[line], line < completed_rows ? line % 251 : 253, sizeof(pixels[line]));
    ff_videodsp_init(&block->fc->vdsp, 8);
    scaled_ref_pos_and_step(block->lc, block->reference, block->motion, 0, block->y, 0, &x, &y, &dx, &dy);
    /* A left-edge block forces a copy. Each physical source row carries its own index. */
    emulated_edge_scaled(block->lc, &src, &stride, &rows, block->reference->ref,
                         x, y, dx, dy, 16, block->height, 0);
    return src[(rows + LUMA_EXTRA_AFTER - 1) * stride];
}
