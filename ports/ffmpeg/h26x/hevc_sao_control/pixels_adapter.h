/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "hevc_sao_pixels.h"

typedef struct ViveCTBView {
    ptrdiff_t origin;
    size_t length;
} ViveCTBView;

static ViveCTBView vive_ctb_view(ptrdiff_t stride, size_t row, int rows)
{
    if (!row || !rows)
        return (ViveCTBView){0, 0};
    ptrdiff_t last = (rows - 1) * stride;
    return (ViveCTBView){ last < 0 ? -last : 0, (size_t)(last < 0 ? -last : last) + row };
}

static void vive_sao_copy_rows(uint8_t *dst, const uint8_t *src, size_t row, int rows,
                               ptrdiff_t ds, ptrdiff_t ss)
{
    ViveCTBView d = vive_ctb_view(ds, row, rows), s = vive_ctb_view(ss, row, rows);
    av_assert0(vive_hevc_sao_blit(src - s.origin, s.length, dst - d.origin, d.length,
               s.origin, ss, d.origin, ds, row, rows));
}

static void copy_CTB(uint8_t *dst, const uint8_t *src, int width, int height,
                     ptrdiff_t ds, ptrdiff_t ss)
{
    uintptr_t alignment = (uintptr_t)dst | (uintptr_t)src | (uintptr_t)ds | (uintptr_t)ss;
    uint64_t bytes;
    av_assert0(vive_hevc_sao_copy_width(width, alignment, &bytes));
    vive_sao_copy_rows(dst, src, bytes, height, ds, ss);
}

static void vive_sao_copy_exact(uint8_t *dst, const uint8_t *src, int bytes)
{
    vive_sao_copy_rows(dst, src, bytes, 1, bytes, bytes);
}

static void copy_pixel(uint8_t *dst, const uint8_t *src, int shift)
{
    vive_sao_copy_exact(dst, src, 1 << shift);
}

static void copy_vert(uint8_t *dst, const uint8_t *src, int shift, int height,
                      ptrdiff_t ds, ptrdiff_t ss)
{
    vive_sao_copy_rows(dst, src, 1 << shift, height, ds, ss);
}

static void copy_CTB_to_hv(const HEVCLayerContext *l, const HEVCSPS *sps, const uint8_t *src,
                           ptrdiff_t stride, int x, int y, int width, int height,
                           int c, int cx, int cy)
{
    const size_t plane_w = sps->width >> sps->hshift[c], plane_h = sps->height >> sps->vshift[c];
    const int shift = sps->pixel_shift;
    const ViveCTBView s = vive_ctb_view(stride, (size_t)width << shift, height);
    av_assert0(vive_hevc_sao_cache(src - s.origin, s.length,
               l->sao_pixel_buffer_h[c], (plane_w * 2 * sps->ctb_height) << shift,
               l->sao_pixel_buffer_v[c], (plane_h * 2 * sps->ctb_width) << shift,
               s.origin, stride, x, y, width, height, plane_w, plane_h, cx, cy, shift));
}

static void restore_tqb_pixels(const HEVCLayerContext *l, const HEVCPPS *pps, const HEVCSPS *sps,
                               uint8_t *dst, const uint8_t *src, ptrdiff_t ds, ptrdiff_t ss,
                               int x, int y, int width, int height, int c)
{
    const size_t row = (size_t)width << sps->pixel_shift;
    const ViveCTBView d = vive_ctb_view(ds, row, height), s = vive_ctb_view(ss, row, height);
    av_assert0(vive_hevc_sao_restore_pcm(src - s.origin, s.length, dst - d.origin, d.length,
               l->is_pcm, (size_t)(sps->min_pu_width + 1) * (sps->min_pu_height + 1),
               s.origin, ss, d.origin, ds, x, y, width, height, sps->log2_min_pu_size,
               sps->min_pu_width, sps->hshift[c], sps->vshift[c], sps->pixel_shift,
               pps->transquant_bypass_enable_flag, sps->pcm_enabled, sps->pcm_loop_filter_disabled));
}
