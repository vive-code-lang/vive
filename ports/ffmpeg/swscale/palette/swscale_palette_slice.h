/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_PALETTE_SLICE_H
#define VIVE_SWSCALE_PALETTE_SLICE_H
#include <vive_swscale_palette.h>
#include <swscale_plane_span.h>
#include <overlap_view.h>

typedef struct SwsPaletteSlice {
    const uint8_t *in[2];
    int input_stride;
    uint8_t *out[4];
    const int *output_stride;
} SwsPaletteSlice;

bool ff_sws_pal_read(uint64_t handle, uint64_t region, uint64_t y, uint64_t x, uint64_t *value);
bool ff_sws_pal_write(uint64_t handle, uint64_t plane, uint64_t y, uint64_t x, uint64_t value);

bool ff_sws_pal_read(uint64_t handle, uint64_t region, uint64_t y, uint64_t x, uint64_t *value)
{
    const SwsPaletteSlice *s = (void *)(uintptr_t)handle;
    *value = s->in[region][(ptrdiff_t)y * s->input_stride + (ptrdiff_t)x];
    return true;
}

bool ff_sws_pal_write(uint64_t handle, uint64_t plane, uint64_t y, uint64_t x, uint64_t value)
{
    const SwsPaletteSlice *s = (void *)(uintptr_t)handle;
    s->out[plane][(ptrdiff_t)y * s->output_stride[plane] + (ptrdiff_t)x] = value;
    return true;
}

static int palette_slice(SwsInternal *c, const uint8_t *const src[], const int ss[], int y, int h,
                         uint8_t *const dst[], const int ds[], int planar)
{
    int w = c->opts.src_w;
    if (!h || !w) return h;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(c->opts.dst_format);
    int components = planar ? desc->nb_components : desc->comp[0].step;
    int planes = planar ? components : 1;
    SwsPaletteSlice s = {{src[0], (const uint8_t *)c->pal_rgb}, ss[0], {0}, ds};
    VivePlaneSpan in = vive_plane_span(h, ss[0], w), bounds[4] = {{0}};
    const uint8_t *indices = src[0] + in.low;
    uint8_t *out[4] = {0};
    bool shared = false;
    for (int p = 0; p < planes; ++p) {
        s.out[p] = dst[p] + (ptrdiff_t)y * ds[p];
        bounds[p] = vive_plane_span(h, ds[p], (size_t)w * (planar ? 1 : components));
        out[p] = s.out[p] + bounds[p].low;
        shared |= ff_vive_overlap_view(indices, in.len, out[p], bounds[p].len).shared != 0;
        shared |= ff_vive_overlap_view(s.in[1], sizeof(c->pal_rgb), out[p], bounds[p].len).shared != 0;
        for (int i = 0; i < p; ++i)
            shared |= ff_vive_overlap_view(out[i], bounds[i].len, out[p], bounds[p].len).shared != 0;
    }
    if (shared) {
        av_assert0(vive_sws_pal_shared((uintptr_t)&s, w, h, components, planar));
    } else if (planar) {
        av_assert0(vive_sws_pal_planar(indices, in.len, s.in[1], sizeof(c->pal_rgb),
                                      out[0], bounds[0].len, out[1], bounds[1].len,
                                      out[2], bounds[2].len, out[3], bounds[3].len,
                                      -in.low, ss[0], -bounds[0].low, ds[0], -bounds[1].low, ds[1],
                                      -bounds[2].low, ds[2], -bounds[3].low, planes == 4 ? ds[3] : 0, w, h, planes == 4));
    } else {
        av_assert0(vive_sws_pal_packed(indices, in.len, s.in[1], sizeof(c->pal_rgb), out[0], bounds[0].len,
                                      -in.low, ss[0], -bounds[0].low, ds[0], w, h, components));
    }
    return h;
}

static int palToRgbWrapper(SwsInternal *c, const uint8_t *const s[], const int ss[], int y, int h,
                           uint8_t *const d[], const int ds[])
{
    return palette_slice(c, s, ss, y, h, d, ds, 0);
}

static int palToGbrpWrapper(SwsInternal *c, const uint8_t *const s[], const int ss[], int y, int h,
                            uint8_t *const d[], const int ds[])
{
    return palette_slice(c, s, ss, y, h, d, ds, 1);
}
#endif
