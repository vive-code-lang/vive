/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "vvc_sao_pixels.h"

typedef struct VVCSAOView {
    ptrdiff_t origin;
    size_t length;
} VVCSAOView;

static VVCSAOView vvc_sao_view(ptrdiff_t stride, size_t row, int rows)
{
    if (!row || !rows)
        return (VVCSAOView){0, 0};
    ptrdiff_t last = (rows - 1) * stride;
    return (VVCSAOView){last < 0 ? -last : 0, (size_t)(last < 0 ? -last : last) + row};
}

static void copy_ctb(uint8_t *dst, const uint8_t *src, int width, int height, ptrdiff_t ds, ptrdiff_t ss)
{
    VVCSAOView d = vvc_sao_view(ds, width, height), s = vvc_sao_view(ss, width, height);
    av_assert0(vive_vvc_sao_blit(src - s.origin, s.length, dst - d.origin, d.length,
               s.origin, ss, d.origin, ds, width, height));
}

static void copy_ctb_to_hv(VVCFrameContext *fc, const uint8_t *src, ptrdiff_t ss, int x, int y,
                           int width, int height, int c, int cx, int cy, int top)
{
    const VVCSPS *sps = fc->ps.sps;
    const VVCPPS *pps = fc->ps.pps;
    const size_t w = pps->width >> sps->hshift[c], h = pps->height >> sps->vshift[c];
    const int shift = sps->pixel_shift;
    const VVCSAOView s = vvc_sao_view(ss, (size_t)width << shift, height);
    av_assert0(vive_vvc_sao_cache(src - s.origin, s.length,
               fc->tab.sao_pixel_buffer_h[c], (w * 2 * pps->ctb_height) << shift,
               fc->tab.sao_pixel_buffer_v[c], (h * 2 * pps->ctb_width) << shift, s.origin, ss,
               x, y, width, height, w, h, cx, cy, shift, top));
}

static void sao_extends_edges(uint8_t *dst, ptrdiff_t ds, const uint8_t *src, ptrdiff_t ss,
                              int width, int height, const VVCFrameContext *fc, int x0, int y0,
                              int cx, int cy, const int edges[4], int c)
{
    const VVCSPS *sps = fc->ps.sps;
    const VVCPPS *pps = fc->ps.pps;
    const int hx = sps->hshift[c], vy = sps->vshift[c], shift = sps->pixel_shift, unit = 1 << shift;
    const size_t w = pps->width >> hx, h = pps->height >> vy;
    const VVCSAOView s = vvc_sao_view(ss, (size_t)width << shift, height);
    const VVCSAOView d = vvc_sao_view(ds, (size_t)(width + 2) << shift, height + 2);
    /* dst is the center of the one-sample halo in FFmpeg's scratch plane. */
    const ptrdiff_t center = d.origin + ds + unit;
    unsigned borders = !!edges[0] | (!!edges[1] << 1) | (!!edges[2] << 2) | (!!edges[3] << 3);
    av_assert0(vive_vvc_sao_extend(src - s.origin, s.length,
               fc->tab.sao_pixel_buffer_h[c], (w * 2 * pps->ctb_height) << shift,
               fc->tab.sao_pixel_buffer_v[c], (h * 2 * pps->ctb_width) << shift,
               dst - center, d.length, s.origin, ss, center, ds, x0 >> hx, y0 >> vy,
               width, height, w, h, cx, cy, shift, borders));
}

static void sao_restore_vb(uint8_t *dst, ptrdiff_t ds, const uint8_t *src, ptrdiff_t ss,
                           int width, int height, int pos, int shift, int vertical)
{
    const size_t row = (size_t)width << shift;
    const VVCSAOView s = vvc_sao_view(ss, row, height), d = vvc_sao_view(ds, row, height);
    av_assert0(vive_vvc_sao_restore_vb(src - s.origin, s.length, dst - d.origin, d.length,
               s.origin, ss, d.origin, ds, width, height, pos, shift, vertical));
}
