/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Copyright (C) 2015 Pedro Arthur */
#include <swscale_row_host.h>

enum { SWD_H_Y, SWD_H_UV, SWD_READ_Y, SWD_READ_UV, SWD_NEUTRAL };
typedef struct {
    SwsFilterDescriptor *d;
    SwsSlice *src, *dst;
    uint32_t *palette;
    FilterContext filter;
} ViveHInit;

bool ff_vive_sws_row_window(uint64_t h, uint64_t p, uint64_t *sy,
                            uint64_t *dy, uint64_t *height, uint64_t *capacity)
{
    SwsFilterDescriptor *d = swd_row(h)->d;
    *sy = d->src->plane[p].sliceY;
    *dy = d->dst->plane[p].sliceY;
    *height = d->dst->plane[p].sliceH;
    *capacity = d->dst->plane[p].available_lines;
    return true;
}

bool ff_vive_sws_row_replace(uint64_t h, uint64_t p, uint64_t y, uint64_t count)
{
    SwsPlane *plane = &swd_row(h)->d->dst->plane[p];
    plane->sliceY = (int)y;
    plane->sliceH = (int)count;
    return true;
}

bool ff_vive_sws_row_height(uint64_t h, uint64_t p, uint64_t count)
{
    swd_row(h)->d->dst->plane[p].sliceH = (int)count;
    return true;
}

bool ff_vive_sws_h_sample(uint64_t h, uint64_t fn, uint64_t p, uint64_t sr,
                          uint64_t dr, uint64_t sw, uint64_t dw)
{
    ViveDescriptorRow *row = swd_row(h);
    SwsInternal *c = row->c;
    SwsFilterDescriptor *d = row->d;
    FilterContext *f = d->instance;
    const uint8_t *src = d->src->plane[p].line[(int)sr];
    int16_t *dst = (int16_t *)d->dst->plane[p].line[(int)dr];
    if (fn == 1)
        c->hyscale_fast(c, dst, dw, src, sw, f->xInc);
    else
        (fn == 2 ? c->hcScale : c->hyScale)(c, dst, dw, src, (int16_t *)f->filter,
                                            f->filter_pos, f->filter_size);
    return true;
}

bool ff_vive_sws_h_chroma_pair(uint64_t h, uint64_t u, uint64_t v, uint64_t du,
                               uint64_t dv, uint64_t sw, uint64_t dw)
{
    ViveDescriptorRow *row = swd_row(h);
    SwsFilterDescriptor *d = row->d;
    FilterContext *f = d->instance;
    row->c->hcscale_fast(row->c, (int16_t *)d->dst->plane[1].line[(int)du],
                        (int16_t *)d->dst->plane[2].line[(int)dv], dw,
                        d->src->plane[1].line[(int)u], d->src->plane[2].line[(int)v], sw, f->xInc);
    return true;
}

bool ff_vive_sws_h_range(uint64_t h, uint64_t chroma, uint64_t u, uint64_t v, uint64_t width)
{
    ViveDescriptorRow *row = swd_row(h);
    SwsInternal *c = row->c;
    SwsSlice *d = row->d->dst;
    if (chroma)
        c->chrConvertRange((int16_t *)d->plane[1].line[(int)u], (int16_t *)d->plane[2].line[(int)v],
                           width, c->chrConvertRange_coeff, c->chrConvertRange_offset);
    else
        c->lumConvertRange((int16_t *)d->plane[0].line[(int)u], width,
                           c->lumConvertRange_coeff, c->lumConvertRange_offset);
    return true;
}

bool ff_vive_sws_h_read(uint64_t h, uint64_t fn, uint64_t y, uint64_t uv, uint64_t target, uint64_t width)
{
    ViveDescriptorRow *row = swd_row(h);
    SwsInternal *c = row->c;
    SwsFilterDescriptor *d = row->d;
    SwsPlane *src = d->src->plane, *dst = d->dst->plane;
    const uint8_t *in[4] = {src[0].line[(int)y], src[1].line[(int)uv],
                            src[2].line[(int)uv], src[3].line[(int)y]};
    uint32_t *pal = ((ColorContext *)d->instance)->pal;
    switch (fn) {
    case 1: c->lumToYV12(dst[0].line[target], in[0], in[1], in[2], width, pal, c->input_opaque); break;
    case 2: c->readLumPlanar(dst[0].line[target], in, width, c->input_rgb2yuv_table, c->input_opaque); break;
    case 3: c->alpToYV12(dst[3].line[target], in[3], in[1], in[2], width, pal, c->input_opaque); break;
    case 4: c->readAlpPlanar(dst[3].line[target], in, width, NULL, c->input_opaque); break;
    case 5: c->chrToYV12(dst[1].line[target], dst[2].line[target], in[0], in[1], in[2], width, pal, c->input_opaque); break;
    case 6: c->readChrPlanar(dst[1].line[target], dst[2].line[target], in, width, c->input_rgb2yuv_table, c->input_opaque); break;
    }
    return true;
}

static int swd_horizontal(SwsInternal *c, SwsFilterDescriptor *d, int y, int height, unsigned stage)
{
    ViveDescriptorRow row = {c, d};
    uint64_t result;
    int f = !!c->hyscale_fast | (!!c->hcscale_fast << 1) | (!!c->lumConvertRange << 2) |
        (!!c->chrConvertRange << 3) | (!!c->lumToYV12 << 4) | (!!c->readLumPlanar << 5) |
        (!!c->alpToYV12 << 6) | (!!c->readAlpPlanar << 7) | (!!c->chrToYV12 << 8) |
        (!!c->readChrPlanar << 9);
    av_assert0(vive_swd_h_rows((uintptr_t)&row, stage, y, height, d->src->width, d->dst->width,
                               d->src->h_chr_sub_sample, d->dst->h_chr_sub_sample, d->src->v_chr_sub_sample,
                               d->alpha, f, &result));
    return (int)result;
}

#define SWD_H_STAGE(fn, stage) \
static int fn(SwsInternal *c, SwsFilterDescriptor *d, int y, int h) \
{ return swd_horizontal(c, d, y, h, stage); }
SWD_H_STAGE(lum_h_scale, SWD_H_Y)
SWD_H_STAGE(chr_h_scale, SWD_H_UV)
SWD_H_STAGE(lum_convert, SWD_READ_Y)
SWD_H_STAGE(chr_convert, SWD_READ_UV)
SWD_H_STAGE(no_chr_scale, SWD_NEUTRAL)
#undef SWD_H_STAGE

bool ff_vive_sws_h_allocate(uint64_t h, uint64_t filter, uint64_t *ok)
{
    ViveHInit *i = (ViveHInit *)(uintptr_t)h;
    if (filter) {
        FilterContext *p = av_malloc(sizeof(*p));
        *ok = p != NULL;
        if (p) { *p = i->filter; i->d->instance = p; }
    } else {
        ColorContext *p = av_malloc(sizeof(*p));
        *ok = p != NULL;
        if (p) { p->pal = i->palette; i->d->instance = p; }
    }
    return true;
}

bool ff_vive_sws_h_connect(uint64_t h, uint64_t stage, uint64_t alpha)
{
    ViveHInit *i = (ViveHInit *)(uintptr_t)h;
    static int (*const process[])(SwsInternal *, SwsFilterDescriptor *, int, int) = {
        lum_h_scale, chr_h_scale, lum_convert, chr_convert, no_chr_scale
    };
    i->d->src = i->src;
    i->d->dst = i->dst;
    if (alpha != 2)
        i->d->alpha = alpha;
    if (stage == SWD_NEUTRAL)
        i->d->instance = NULL;
    i->d->process = process[stage];
    return true;
}

static int swd_install_h(ViveHInit *i, int stage)
{
    uint64_t result;
    av_assert0(vive_swd_h_init((uintptr_t)i, stage, !!isALPHA(i->src->fmt), !!isALPHA(i->dst->fmt),
                               (int64_t)AVERROR(ENOMEM), &result));
    return (int)result;
}

int ff_init_desc_fmt_convert(SwsFilterDescriptor *d, SwsSlice *s, SwsSlice *t, uint32_t *pal)
{ return swd_install_h(&(ViveHInit){d, s, t, pal}, SWD_READ_Y); }

int ff_init_desc_cfmt_convert(SwsFilterDescriptor *d, SwsSlice *s, SwsSlice *t, uint32_t *pal)
{ return swd_install_h(&(ViveHInit){d, s, t, pal}, SWD_READ_UV); }

int ff_init_desc_hscale(SwsFilterDescriptor *d, SwsSlice *s, SwsSlice *t, uint16_t *f, int *pos, int taps, int inc)
{ return swd_install_h(&(ViveHInit){d, s, t, NULL, {f, pos, taps, inc}}, SWD_H_Y); }

int ff_init_desc_chscale(SwsFilterDescriptor *d, SwsSlice *s, SwsSlice *t, uint16_t *f, int *pos, int taps, int inc)
{ return swd_install_h(&(ViveHInit){d, s, t, NULL, {f, pos, taps, inc}}, SWD_H_UV); }

int ff_init_desc_no_chr(SwsFilterDescriptor *d, SwsSlice *s, SwsSlice *t)
{ return swd_install_h(&(ViveHInit){d, s, t}, SWD_NEUTRAL); }
