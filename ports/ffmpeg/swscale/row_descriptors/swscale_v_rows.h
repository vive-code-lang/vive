/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Copyright (C) 2015 Pedro Arthur */
#include <swscale_row_host.h>

enum { SWD_V_Y, SWD_V_UV, SWD_V_PACKED, SWD_V_PLANES };
typedef struct {
    ViveDescriptorRow row;
    VScalerContext *axis[2];
} ViveVRow;

typedef struct {
    SwsInternal *c;
    SwsFilterDescriptor *d;
    SwsSlice *src, *dst;
} ViveVInit;

typedef struct {
    SwsInternal *c;
    yuv2planar1_fn single;
    yuv2planarX_fn planar;
    yuv2interleavedX_fn interleaved;
    yuv2packed1_fn packed1;
    yuv2packed2_fn packed2;
    yuv2packedX_fn packedX;
    yuv2anyX_fn any;
} ViveVBindings;

bool ff_vive_sws_v_position(uint64_t handle, uint64_t axis, uint64_t y, uint64_t *position)
{
    ViveVRow *r = (ViveVRow *)(uintptr_t)handle;
    *position = r->axis[axis]->filter_pos[y];
    return true;
}

bool ff_vive_sws_v_weights(uint64_t handle, uint64_t axis, uint64_t y, uint64_t *a, uint64_t *b)
{
    ViveVRow *r = (ViveVRow *)(uintptr_t)handle;
    const uint16_t *weights = r->axis[axis]->filter[0] + 2 * y;
    *a = weights[0];
    *b = weights[1];
    return true;
}

bool ff_vive_sws_v_planar(uint64_t handle, uint64_t fn, uint64_t p, uint64_t first, uint64_t y,
                          uint64_t offset, uint64_t width, uint64_t phase)
{
    ViveVRow *r = (ViveVRow *)(uintptr_t)handle;
    SwsInternal *c = r->row.c;
    SwsFilterDescriptor *d = r->row.d;
    VScalerContext *v = d->instance;
    const int16_t **src = (const int16_t **)swd_line(d->src, p, (int)first);
    uint8_t *dst = *swd_line(d->dst, p, (int)y);
    const uint8_t *dither = p == 1 || p == 2 ? c->chrDither8 : c->lumDither8;
    const int16_t *weights = (const int16_t *)v->filter[p == 3] + offset;
    switch (fn) {
    case 0: v->pfn.yuv2planar1(*src, dst, width, dither, phase); break;
    case 1: v->pfn.yuv2planarX(weights, v->filter_size, src, dst, width, dither, phase); break;
    case 2: v->pfn.yuv2interleavedX(c->opts.dst_format, dither, weights, v->filter_size, src,
                                   (const int16_t **)swd_line(d->src, 2, (int)first), dst, width); break;
    }
    return true;
}

bool ff_vive_sws_v_color(uint64_t h, uint64_t fn, uint64_t y, uint64_t cy, uint64_t fy, uint64_t fc,
                         uint64_t off_y, uint64_t off_c, uint64_t width, uint64_t ay, uint64_t ac)
{
    ViveVRow *r = (ViveVRow *)(uintptr_t)h;
    SwsInternal *c = r->row.c;
    SwsFilterDescriptor *d = r->row.d;
    VScalerContext *v = d->instance;
    const int16_t **sy = (const int16_t **)swd_line(d->src, 0, (int)fy);
    const int16_t **su = (const int16_t **)swd_line(d->src, 1, (int)fc);
    const int16_t **sv = (const int16_t **)swd_line(d->src, 2, (int)fc);
    const int16_t **sa = d->alpha ? (const int16_t **)swd_line(d->src, 3, (int)fy) : NULL;
    const int16_t *wy = (int16_t *)v[0].filter[0] + off_y;
    const int16_t *wc = (int16_t *)v[1].filter[0] + off_c;
    uint8_t *dst = *swd_line(d->dst, 0, (int)y);
    switch (fn) {
    case 3: v->pfn.yuv2packed1(c, *sy, su, sv, sa ? *sa : NULL, dst, width, ac, y); break;
    case 4: v->pfn.yuv2packed2(c, sy, su, sv, sa, dst, width, ay, ac, y); break;
    case 5: v->yuv2packedX(c, wy, sy, v[0].filter_size, wc, su, sv, v[1].filter_size, sa, dst, width, y); break;
    case 6: {
        uint8_t *planes[4] = {dst, *swd_line(d->dst, 1, (int)cy), *swd_line(d->dst, 2, (int)cy),
                              d->alpha ? *swd_line(d->dst, 3, (int)y) : NULL};
        v->pfn.yuv2anyX(c, wy, sy, v[0].filter_size, wc, su, sv, v[1].filter_size, sa, planes, width, y);
        break;
    }
    }
    return true;
}

bool ff_vive_sws_v_mmx_weights(uint64_t h, uint64_t luma, uint64_t chroma)
{
    SwsInternal *c = swd_row(h)->c;
    c->lumMmxFilter[2] = c->lumMmxFilter[3] = luma;
    c->chrMmxFilter[2] = c->chrMmxFilter[3] = chroma;
    return true;
}

bool ff_vive_sws_v_warn(uint64_t h)
{
    SwsInternal *c = swd_row(h)->c;
    av_log(c, AV_LOG_INFO, "Optimized 2 tap filter code cannot be used\n");
    c->warned_unuseable_bilinear = 1;
    return true;
}

static int swd_vertical(SwsInternal *c, SwsFilterDescriptor *d, int y, unsigned kind)
{
    VScalerContext *v = d->instance;
    ViveVRow r = {{c, d}, {v, kind >= SWD_V_PACKED ? v + 1 : v}};
    uint64_t result;
    int flags = !!c->yuv2packed1 | (!!c->yuv2packed2 << 1) | (!!c->yuv2nv12cX << 2) |
        (!!c->warned_unuseable_bilinear << 3);
    av_assert0(vive_swd_v_rows((uintptr_t)&r, kind, y, d->dst->width, d->dst->h_chr_sub_sample,
                               d->dst->v_chr_sub_sample, d->alpha, v->filter_size,
                               r.axis[1]->filter_size, v->isMMX, c->uv_offx2, flags, &result));
    return (int)result;
}

#define SWD_V_STAGE(fn, stage) \
static int fn(SwsInternal *c, SwsFilterDescriptor *d, int y, int h) \
{ return swd_vertical(c, d, y, stage); }
SWD_V_STAGE(lum_planar_vscale, SWD_V_Y)
SWD_V_STAGE(chr_planar_vscale, SWD_V_UV)
SWD_V_STAGE(packed_vscale, SWD_V_PACKED)
SWD_V_STAGE(any_vscale, SWD_V_PLANES)
#undef SWD_V_STAGE

bool ff_vive_sws_v_create(uint64_t h, uint64_t slot, uint64_t kind, uint64_t count,
                          uint64_t alpha, uint64_t *ok)
{
    ViveVInit *i = (ViveVInit *)(uintptr_t)h;
    SwsFilterDescriptor *d = i->d + slot;
    static int (*const process[])(SwsInternal *, SwsFilterDescriptor *, int, int) = {
        lum_planar_vscale, chr_planar_vscale, packed_vscale, any_vscale
    };
    VScalerContext *v = count == 1 ? av_mallocz(sizeof(*v)) : av_calloc(count, sizeof(*v));
    *ok = v != NULL;
    if (v) {
        d->src = i->src;
        d->dst = i->dst;
        d->process = process[kind];
        d->instance = v;
        if (kind != SWD_V_UV)
            d->alpha = alpha;
    }
    return true;
}

bool ff_vive_sws_v_ready(uint64_t h)
{
    SwsInternal *c = ((ViveVInit *)(uintptr_t)h)->c;
    ff_init_vscale_pfn(c, c->yuv2plane1, c->yuv2planeX, c->yuv2nv12cX,
                       c->yuv2packed1, c->yuv2packed2, c->yuv2packedX, c->yuv2anyX, c->use_mmx_vfilter);
    return true;
}

int ff_init_vscale(SwsInternal *c, SwsFilterDescriptor *d, SwsSlice *s, SwsSlice *t)
{
    enum AVPixelFormat fmt = c->opts.dst_format;
    ViveVInit i = {c, d, s, t};
    uint64_t result;
    av_assert0(vive_swd_v_init((uintptr_t)&i, !!isPlanarYUV(fmt), !!isGray(fmt), !!isALPHA(fmt),
                               c->needAlpha, !!c->yuv2packedX, (int64_t)AVERROR(ENOMEM), &result));
    return (int)result;
}

bool ff_vive_sws_v_axis(uint64_t h, uint64_t slot, uint64_t packed, uint64_t axis, uint64_t mmx)
{
    ViveVBindings *b = (ViveVBindings *)(uintptr_t)h;
    SwsInternal *c = b->c;
    VScalerContext *v = (VScalerContext *)c->desc[slot].instance + (packed ? axis : 0);
    v->filter_size = axis ? c->vChrFilterSize : c->vLumFilterSize;
    v->filter_pos = axis ? c->vChrFilterPos : c->vLumFilterPos;
    v->isMMX = mmx;
    uint16_t *filter = (uint16_t *)(axis ? c->vChrFilter : c->vLumFilter);
    if (!packed && mmx)
        filter = (uint16_t *)(axis ? c->chrMmxFilter : c->lumMmxFilter);
    v->filter[0] = filter;
    if (!packed && !axis)
        v->filter[1] = mmx ? (uint16_t *)c->alpMmxFilter : filter;
    return true;
}

bool ff_vive_sws_v_callback(uint64_t h, uint64_t slot, uint64_t kind, uint64_t packed)
{
    ViveVBindings *b = (ViveVBindings *)(uintptr_t)h;
    VScalerContext *v = b->c->desc[slot].instance;
    switch (kind) {
    case 0: v->pfn.yuv2planar1 = b->single; break;
    case 1: v->pfn.yuv2planarX = b->planar; break;
    case 2: v->pfn.yuv2interleavedX = b->interleaved; break;
    case 3: v->pfn.yuv2packed1 = b->packed1; break;
    case 4: v->pfn.yuv2packed2 = b->packed2; break;
    case 6: v->pfn.yuv2anyX = b->any; break;
    }
    if (packed)
        v->yuv2packedX = b->packedX;
    return true;
}

void ff_init_vscale_pfn(SwsInternal *c, yuv2planar1_fn one, yuv2planarX_fn planar, yuv2interleavedX_fn uv,
                        yuv2packed1_fn packed1, yuv2packed2_fn packed2, yuv2packedX_fn packedX,
                        yuv2anyX_fn any, int use_mmx)
{
    ViveVBindings b = {c, one, planar, uv, packed1, packed2, packedX, any};
    enum AVPixelFormat f = c->opts.dst_format;
    av_assert0(vive_swd_v_bind((uintptr_t)&b, c->numDesc, !!c->is_internal_gamma, !!isPlanarYUV(f),
                               !!isGray(f), !!isALPHA(f), c->vLumFilterSize, c->vChrFilterSize, use_mmx,
                               !!uv, !!c->yuv2packed1, !!c->yuv2packed2, !!packedX));
}
