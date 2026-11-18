/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/imgutils.h"
#include <vive_sws_legacy.h>
#include <swscale_plane_span.h>

typedef struct ViveSliceCall {
    SwsInternal *c;
    const uint8_t *src[4];
    uint8_t *dst[4];
    int stride[2][4];
} ViveSliceCall;

static ViveSliceCall *sws_slice_call(uint64_t h)
{
    return (ViveSliceCall *)(uintptr_t)h;
}

bool ff_vive_sws_image_traits(uint64_t h, uint64_t out, uint64_t *height, uint64_t *sub,
                              uint64_t *bayer, uint64_t *palette, uint64_t *planar, uint64_t *alpha,
                              uint64_t *required, uint64_t *usable)
{
    ViveSliceCall *s = sws_slice_call(h);
    SwsInternal *c = s->c;
    enum AVPixelFormat fmt = out ? c->opts.dst_format : c->opts.src_format;
    const uint8_t *const *data = out ? (const uint8_t *const *)s->dst : s->src;
    *height = out ? c->opts.dst_h : c->opts.src_h;
    *sub = out ? c->chrDstVSubSample : c->chrSrcVSubSample;
    *bayer = !!isBayer(fmt);
    *palette = !!usePal(fmt);
    *planar = !!isPlanar(fmt);
    *alpha = !!isALPHA(fmt);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    *required = *usable = 0;
    for (int i = 0; i < 4; i++) {
        *required |= 1U << desc->comp[i].plane;
        if (data[i] && s->stride[out][i]) *usable |= 1U << i;
    }
    return true;
}

bool ff_vive_sws_slice_stages(uint64_t h, uint64_t *direct, uint64_t *children, uint64_t *dither,
                              uint64_t *alpha, uint64_t *source_xyz, uint64_t *target_xyz)
{
    SwsInternal *c = sws_slice_call(h)->c;
    SwsContext *s = &c->opts, *first = c->cascaded_context[0];
    int xyz_copy = c->srcXYZ && c->dstXYZ && s->src_w == s->dst_w && s->src_h == s->dst_h;
    *direct = c->convert_unscaled != NULL;
    *children = first ? (c->cascaded_context[2] ? 3 : 2) : 0;
    *dither = (s->flags & SWS_BITEXACT) && s->dither == SWS_DITHER_ED && c->dither_error[0];
    *alpha = c->src0Alpha && !c->dst0Alpha && isALPHA(s->dst_format);
    *source_xyz = c->srcXYZ && !xyz_copy;
    *target_xyz = c->dstXYZ && !xyz_copy;
    return true;
}

bool ff_vive_sws_child_range(uint64_t h, uint64_t i, uint64_t *height, uint64_t *filled, uint64_t *direct)
{
    SwsInternal *c = sws_slice_call(h)->c;
    *height = c->cascaded_context[i]->dst_h;
    *filled = c->cascade_produced[i];
    *direct = sws_internal(c->cascaded_context[i])->convert_unscaled != NULL;
    return true;
}

bool ff_vive_sws_child_rows(uint64_t h, uint64_t i, uint64_t filled)
{
    sws_slice_call(h)->c->cascade_produced[i] = filled;
    return true;
}

bool ff_vive_sws_child_slice(uint64_t h, uint64_t i, uint64_t last, uint64_t sy, uint64_t sh,
                             uint64_t dy, uint64_t dh, uint64_t *status)
{
    ViveSliceCall *s = sws_slice_call(h);
    SwsInternal *c = s->c;
    SwsContext *child = c->cascaded_context[i];
    const uint8_t *planes[4] = { 0 };
    const uint8_t *const *input = s->src;
    const int *is = s->stride[0];
    if (i) {
        SwsInternal *step = sws_internal(child);
        is = c->cascaded_tmpStride[i - 1];
        input = planes;
        for (int p = 0; p < 4; p++) {
            const uint8_t *base = c->cascaded_tmp[i - 1][p];
            if (!base) continue;
            unsigned shift = p == 1 || p == 2 ? step->chrSrcVSubSample : 0;
            uint64_t row = p == 1 && usePal(child->src_format) ? 0 : sy >> shift;
            planes[p] = base + (ptrdiff_t)row * is[p];
        }
    }
    uint8_t *const *output = last ? s->dst : c->cascaded_tmp[i];
    const int *os = last ? s->stride[1] : c->cascaded_tmpStride[i];
    SwsInternal *worker = sws_internal(child);
    const AVFrame *frames[] = {i ? NULL : ff_vive_sws_frame(c, 0),
                               last ? ff_vive_sws_frame(c, 1) : NULL};
    const AVFrame *const *outer = worker->frame_backing;
    worker->frame_backing = frames;
    *status = scale_internal(child, input, is, sy, sh, output, os, dy, dh);
    worker->frame_backing = outer;
    return true;
}

bool ff_vive_sws_slice_error(uint64_t h, uint64_t kind, uint64_t y, uint64_t n)
{
    SwsInternal *c = sws_slice_call(h)->c;
    switch (kind) {
    case 0: av_log(c, AV_LOG_ERROR, "One of the input parameters to sws_scale() is NULL, please check the calling code\n"); break;
    case 1: av_log(c, AV_LOG_ERROR, "Slice parameters %d, %d are invalid\n", (int)y, (int)n); break;
    case 2: av_log(c, AV_LOG_ERROR, "bad src image pointers\n"); break;
    case 3: av_log(c, AV_LOG_ERROR, "bad dst image pointers\n"); break;
    case 4: av_log(c, AV_LOG_ERROR, "Slices start in the middle!\n"); break;
    }
    return true;
}

bool ff_vive_sws_clear_dither(uint64_t h)
{
    SwsInternal *c = sws_slice_call(h)->c;
    for (int i = 0; i < 4; i++)
        memset(c->dither_error[i], 0, (c->opts.dst_w + 2U) * sizeof(*c->dither_error[i]));
    return true;
}

bool ff_vive_sws_slice_palette(uint64_t h)
{
    ViveSliceCall *s = sws_slice_call(h);
    ff_update_palette(s->c, (const uint32_t *)s->src[1]);
    return true;
}

bool ff_vive_sws_slice_scratch(uint64_t h, uint64_t xyz, uint64_t rows, uint64_t *ok)
{
    ViveSliceCall *s = sws_slice_call(h);
    SwsInternal *c = s->c;
    const int stride = s->stride[0][0];
    const int width = c->opts.src_w;
    const int packed = width * (xyz ? 6 : 4);
    VivePlaneSpan in = vive_plane_span(rows, stride, packed);
    size_t size = rows * packed;
    uint8_t **storage = xyz ? &c->xyz_scratch : &c->rgb0_scratch;
    unsigned *allocated = xyz ? &c->xyz_scratch_allocated : &c->rgb0_scratch_allocated;
    av_fast_malloc(storage, allocated, size + 32);
    *ok = *storage != NULL;
    if (!*ok) return true;
    /* Synthesized rows have no caller-supplied padding. */
    memset(*storage + size, 0, 32);
    if (xyz) {
        c->xyz12Torgb48(c, *storage, packed, s->src[0], stride, width, rows);
    } else {
        av_assert0(vive_sws_opaque_pixels(s->src[0] + in.low, in.len, *storage, size,
                                         -in.low, stride, width, rows, c->src0Alpha - 1));
    }
    s->src[0] = *storage;
    s->stride[0][0] = packed;
    return true;
}

bool ff_vive_sws_store_mosaic(uint64_t h, uint64_t start, uint64_t rows, uint64_t *allocated)
{
    ViveSliceCall *s = sws_slice_call(h);
    SwsInternal *c = s->c;
    const int stride = s->stride[0][0];
    int pair = av_image_get_linesize(c->opts.src_format, FFALIGN(c->opts.src_w, 2), 0);
    int pitch = FFALIGN(pair, 32);
    size_t bytes = (size_t)pitch * c->opts.src_h + 32;
    av_fast_malloc(&c->rgb0_scratch, &c->rgb0_scratch_allocated, bytes);
    *allocated = c->rgb0_scratch != NULL;
    if (!*allocated) return true;
    /* Odd-width Bayer operations consume the other sample in the final
     * mosaic pair. Its single sample fits the public 16-byte input margin. */
    VivePlaneSpan in = vive_plane_span(rows, stride, pair);
    av_assert0(vive_sws_stash_rows(s->src[0] + in.low, in.len, c->rgb0_scratch, bytes,
                                  -in.low, stride, start, pitch, pair, rows));
    s->src[0] = c->rgb0_scratch;
    s->stride[0][0] = pitch;
    return true;
}

bool ff_vive_sws_slice_direction(uint64_t h, uint64_t direction)
{
    sws_slice_call(h)->c->sliceDir = (int)(int64_t)direction;
    return true;
}

bool ff_vive_sws_adjust_plane(uint64_t h, uint64_t out, uint64_t plane, uint64_t step, uint64_t reverse)
{
    ViveSliceCall *s = sws_slice_call(h);
    int *pitch = &s->stride[out][plane];
    ptrdiff_t delta = (ptrdiff_t)(int64_t)step * *pitch;
    if (out) {
        if (s->dst[plane]) s->dst[plane] += delta;
    } else if (s->src[plane]) {
        s->src[plane] += delta;
    }
    if (reverse) *pitch = -*pitch;
    return true;
}

bool ff_vive_sws_visible_planes(uint64_t h, uint64_t out, uint64_t keep, uint64_t *mask)
{
    ViveSliceCall *s = sws_slice_call(h);
    const uint8_t **data = out ? (const uint8_t **)s->dst : s->src;
    *mask = 0;
    for (int i = 0; i < 4; i++) {
        if (!(keep & (1U << i))) data[i] = NULL;
        if (data[i]) *mask |= 1U << i;
    }
    return true;
}

bool ff_vive_sws_dispatch_rows(uint64_t h, uint64_t direct, uint64_t sy, uint64_t sh,
                               uint64_t dy, uint64_t dh, uint64_t *status, uint64_t *next)
{
    ViveSliceCall *s = sws_slice_call(h);
    SwsInternal *c = s->c;
    *status = direct ? c->convert_unscaled(c, s->src, s->stride[0], sy, sh, s->dst, s->stride[1])
                     : ff_swscale(c, s->src, s->stride[0], sy, sh, s->dst, s->stride[1], dy, dh);
    *next = c->dstY;
    return true;
}

bool ff_vive_sws_finish_xyz(uint64_t h, uint64_t y, uint64_t rows)
{
    ViveSliceCall *s = sws_slice_call(h);
    int stride = s->stride[1][0];
    uint8_t *dst = s->dst[0] + (ptrdiff_t)y * stride;
    s->c->rgb48Toxyz12(s->c, dst, stride, dst, stride, s->c->opts.dst_w, rows);
    return true;
}

static int scale_internal(SwsContext *sws, const uint8_t *const src[], const int src_stride[],
                          int sy, int sh, uint8_t *const dst[], const int dst_stride[], int dy, int dh)
{
    ViveSliceCall job = { .c = sws_internal(sws) };
    int provided = src && dst && src_stride && dst_stride;
    if (provided) {
        memcpy(job.src, src, sizeof(job.src));
        memcpy(job.dst, dst, sizeof(job.dst));
        memcpy(job.stride[0], src_stride, sizeof(job.stride[0]));
        memcpy(job.stride[1], dst_stride, sizeof(job.stride[1]));
    }
    uint64_t status;
    av_assert0(vive_sws_convert_slice((uintptr_t)&job, provided, sy, sh, dy, dh, job.c->sliceDir,
                                     AVERROR(EINVAL), AVERROR(ENOMEM), &status));
    return (int)(int64_t)status;
}
