/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "dnxhd_blocks_plane.h"
#ifdef VIVE_DNXHD_BLOCKS_LOCAL
#include VIVE_DNXHD_BLOCKS_LOCAL
#else
#include "dnxhd_blocks_vive.h"
#endif

static inline uint8_t *dnxhd_edge_plane(DNXHDEncContext *s, unsigned p)
{
    return p ? s->edge_buf_uv[p - 1] : s->edge_buf_y;
}

bool vdnb_pad(uint64_t handle, uint64_t plane, uint64_t first, uint64_t input_pitch,
              uint64_t output_pitch, uint64_t columns, uint64_t valid_w, uint64_t valid_h)
{
    DNXHDEncContext *s = (void *)(uintptr_t)handle;
    s->m.c.vdsp.emulated_edge_mc(dnxhd_edge_plane(s, plane),
                                 s->thread[0]->src[plane] + (ptrdiff_t)first,
                                 output_pitch, input_pitch, columns, 16, 0, 0, valid_w, valid_h);
    return true;
}

bool vdnb_read(uint64_t handle, uint64_t at, uint64_t plane, uint64_t padded,
               uint64_t first, uint64_t pitch, uint64_t mirrored)
{
    DNXHDEncContext *s = (void *)(uintptr_t)handle;
    const uint8_t *src = padded ? dnxhd_edge_plane(s, plane) : s->thread[0]->src[plane];
    (mirrored ? s->get_pixels_8x4_sym : s->m.pdsp.get_pixels)
        (s->blocks[at], src + (ptrdiff_t)first, (ptrdiff_t)pitch);
    return true;
}

bool vdnb_clear(uint64_t handle, uint64_t at)
{
    DNXHDEncContext *s = (void *)(uintptr_t)handle;
    s->m.c.bdsp.clear_block(s->blocks[at]);
    return true;
}

static inline void dnxhd_read_symmetric(int16_t *restrict block, const uint8_t *src,
                                         ptrdiff_t stride, int wide)
{
    VivePlaneSpan input = vive_plane_span(4, stride, 8U << wide);
    vive_dnxhd_mirror(src + input.low, input.len, (uint8_t *)block, 64 * sizeof(*block),
                      -input.low, stride, wide, HAVE_BIGENDIAN);
}

static void dnxhd_8bit_get_pixels_8x4_sym(int16_t *restrict block, const uint8_t *src, ptrdiff_t pitch)
{
    dnxhd_read_symmetric(block, src, pitch, 0);
}

static void dnxhd_10bit_get_pixels_8x4_sym(int16_t *restrict block, const uint8_t *src, ptrdiff_t pitch)
{
    dnxhd_read_symmetric(block, src, pitch, 1);
}

static inline void dnxhd_get_blocks(DNXHDEncContext *s, int x, int y)
{
    vive_dnxhd_load_blocks((uintptr_t)s, x, y, s->m.c.avctx->width, s->m.c.avctx->height,
                           s->m.c.mb_height, s->bit_depth == 10, s->is_444, s->interlaced,
                           !!s->m.c.vdsp.emulated_edge_mc, s->m.c.linesize, s->m.c.uvlinesize,
                           (int)s->dct_y_offset, (int)s->dct_uv_offset);
}

static inline int dnxhd_switch_matrix(DNXHDEncContext *s, int i)
{
    uint64_t plane;
    vive_dnxhd_component(i, s->is_444, &plane);
    return plane;
}
