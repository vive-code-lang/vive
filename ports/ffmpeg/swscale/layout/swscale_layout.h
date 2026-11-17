/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sws_layout.h>
#include "libavutil/imgutils.h"
#include <swscale_avframe_span.h>
#include <swscale_plane_span.h>
#include <swscale_half_chroma.h>
#include <overlap_view.h>
#include <swscale_layout_order.h>

bool ff_vive_sws_load_layout(uint64_t job, uint64_t k, uint64_t y, uint64_t x, uint64_t *value)
{
    const SwsWordSource *s = &((SwsWordImage *)(uintptr_t)job)->src[k];
    const uint8_t *p = s->at + (ptrdiff_t)y * s->pitch + (ptrdiff_t)x * s->step;
    if (s->bytes == 1) *value = *p;
    else if (s->bytes == 4) *value = AV_RL32(p);
    else *value = s->big ? AV_RB16(p) : AV_RL16(p);
    return true;
}

bool ff_vive_sws_store_layout(uint64_t job, uint64_t k, uint64_t y, uint64_t x, uint64_t value)
{
    const SwsWordTarget *d = &((SwsWordImage *)(uintptr_t)job)->dst[k];
    uint8_t *p = d->at + (ptrdiff_t)y * d->pitch + (ptrdiff_t)x * d->step;
    if (d->bytes == 1) *p = value;
    else if (d->bytes == 4) AV_WL32(p, value);
    else if (d->big) AV_WB16(p, value);
    else AV_WL16(p, value);
    return true;
}

static void sws_repack_component(const uint8_t *src, int ss, int spacing,
                                 uint8_t *dst, int ds, int step, int width, int rows,
                                 int bytes, int depth, int shift, int big,
                                 const AVComponentDescriptor *target, int to_big,
                                 bool rgb, bool packed_10)
{
    if (!width || !rows)
        return;
    VivePlaneSpan s = vive_plane_span(rows, ss, (size_t)(width - 1) * spacing + bytes);
    VivePlaneSpan d = vive_plane_span(rows, ds, (size_t)(width - 1) * step + 2);
    av_assert0(vive_sws_repack_rows(src + s.low, s.len, dst + d.low, d.len,
                                   -s.low, ss, spacing, -d.low, ds, step, width, rows,
                                   bytes, depth, shift, big, target->depth, target->shift,
                                   to_big, rgb, packed_10));
}

static void sws_pack_rgb10_slice(SwsInternal *c, const uint8_t *const src[], const int ss[],
                                 uint8_t *dst, int ds, int rows,
                                 const AVPixFmtDescriptor *from)
{
    bool swap = c->opts.dst_format == AV_PIX_FMT_X2BGR10LE;
    int planes[] = { from->comp[swap ? 2 : 0].plane, from->comp[1].plane,
                     from->comp[swap ? 0 : 2].plane };
    size_t n = (size_t)c->opts.src_w * 2;
    for (int y = 0; y < rows; y++) {
        const uint8_t *p[3];
        for (int k = 0; k < 3; k++)
            p[k] = src[planes[k]] + (ptrdiff_t)y * ((ss[planes[k]] >> 1) * 2);
        av_assert0(vive_sws_pack_rgb10(p[0], n, p[1], n, p[2], n,
                                      dst + (ptrdiff_t)y * ds, n * 2, c->opts.src_w,
                                      from->comp[0].depth, !!(from->flags & AV_PIX_FMT_FLAG_BE)));
    }
}

static int sws_repack_image(SwsInternal *c, const uint8_t *const src[], const int ss[],
                            int y, int h, uint8_t *const dst[], const int ds[])
{
    const AVPixFmtDescriptor *from = av_pix_fmt_desc_get(c->opts.src_format);
    const AVPixFmtDescriptor *to = av_pix_fmt_desc_get(c->opts.dst_format);
    const uint16_t opaque = UINT16_MAX;
    bool rgb = !!(from->flags & AV_PIX_FMT_FLAG_RGB);
    bool source_10 = c->opts.src_format == AV_PIX_FMT_X2RGB10LE || c->opts.src_format == AV_PIX_FMT_X2BGR10LE;
    bool target_10 = c->opts.dst_format == AV_PIX_FMT_X2RGB10LE || c->opts.dst_format == AV_PIX_FMT_X2BGR10LE;
    const AVPixFmtDescriptor *packed = from->flags & AV_PIX_FMT_FLAG_PLANAR ? to : from;
    bool reverse = source_10 ? c->opts.src_format == AV_PIX_FMT_X2BGR10LE :
                   target_10 ? c->opts.dst_format == AV_PIX_FMT_X2BGR10LE :
                   rgb && packed->comp[0].offset > packed->comp[2].offset;
    SwsWordImage image = {0};
    for (int k = 0; k < to->nb_components; k++) {
        int i = reverse && k < 3 ? 2 - k : k;
        const AVComponentDescriptor *d = &to->comp[i];
        bool chroma = !rgb && i != 0;
        int width = chroma ? c->opts.src_w / 2 : c->opts.src_w;
        int rows = chroma ? AV_CEIL_RSHIFT(h, 1) : h;
        int pitch = ds[d->plane];
        ptrdiff_t offset = (ptrdiff_t)y * pitch;
        if (chroma) offset /= 2;
        if (rgb && (to->flags & AV_PIX_FMT_FLAG_PLANAR)) {
            offset = (offset / 2) * 2;
            pitch = (pitch >> 1) * 2;
        }
        SwsWordTarget *out = &image.dst[k];
        *out = (SwsWordTarget){ .at = dst[d->plane] + offset + d->offset, .pitch = pitch,
                                .step = d->step, .bytes = 2, .plane = d->plane,
                                .big = !!(to->flags & AV_PIX_FMT_FLAG_BE) };
        sws_layout_bounds(out->at, pitch, out->step, 2, width, rows, &out->first, &out->end);
        if (i < from->nb_components) {
            const AVComponentDescriptor *s = &from->comp[i];
            pitch = ss[s->plane];
            if (rgb && (from->flags & AV_PIX_FMT_FLAG_PLANAR))
                pitch = (pitch >> 1) * 2;
            SwsWordSource *in = &image.src[k];
            *in = (SwsWordSource){ .at = src[s->plane] + s->offset, .pitch = pitch, .step = s->step,
                                   .bytes = s->depth <= 8 ? 1 : 2, .plane = s->plane,
                                   .big = !!(from->flags & AV_PIX_FMT_FLAG_BE) };
            sws_layout_bounds(in->at, pitch, in->step, in->bytes, width, rows, &in->first, &in->end);
        }
    }
    if (sws_layout_shared(&image)) {
        if (source_10)
            image.src[4] = (SwsWordSource){.at = src[0], .pitch = ss[0], .step = 4, .bytes = 4};
        if (target_10)
            image.dst[4] = (SwsWordTarget){.at = dst[0] + (ptrdiff_t)y * ds[0],
                                           .pitch = ds[0], .step = 4, .bytes = 4};
        av_assert0(vive_sws_ordered_layout((uintptr_t)&image, c->opts.src_w, h,
                                          source_10 ? 2 : target_10 ? 3 : rgb,
                                          from->comp[0].depth, from->comp[0].shift,
                                          to->comp[0].depth, to->comp[0].shift,
                                          from->nb_components, to->nb_components));
    } else if (target_10) {
        sws_pack_rgb10_slice(c, src, ss, dst[0] + (ptrdiff_t)y * ds[0], ds[0], h, from);
    } else {
        for (int k = 0; k < to->nb_components; k++) {
            int i = reverse && k < 3 ? 2 - k : k;
            const AVComponentDescriptor *d = &to->comp[i];
            const SwsWordTarget *out = &image.dst[k];
            const SwsWordSource *in = &image.src[k];
            bool chroma = !rgb && i != 0;
            int width = chroma ? c->opts.src_w / 2 : c->opts.src_w;
            int rows = chroma ? AV_CEIL_RSHIFT(h, 1) : h;
            if (in->at) {
                const AVComponentDescriptor *s = &from->comp[i];
                sws_repack_component(in->at, in->pitch, in->step, out->at, out->pitch, out->step,
                                     width, rows, in->bytes, s->depth, s->shift, in->big,
                                     d, out->big, rgb, source_10);
            } else {
                sws_repack_component((const uint8_t *)&opaque, 0, 0, out->at, out->pitch, out->step,
                                     width, rows, 2, 16, 0, AV_HAVE_BIGENDIAN, d, out->big, true, false);
            }
        }
    }
    return h;
}

static void sws_swap_window(const uint8_t *src, int sp, uint8_t *dst, int dp,
                            int width, int rows, int bytes)
{
    VivePlaneSpan s = vive_plane_span(rows, sp, (size_t)width * bytes);
    VivePlaneSpan d = vive_plane_span(rows, dp, (size_t)width * bytes);
    uint8_t *target = dst + d.low;
    FFViveOverlapView v = ff_vive_overlap_view(src + s.low, s.len, target, d.len);
    if (v.shared)
        av_assert0(vive_sws_swap_shared(v.prefix, v.before, v.suffix, v.after, target, d.len,
                                       v.middle, v.shared, -s.low, sp, -d.low, dp, width, rows, bytes));
    else
        av_assert0(vive_sws_swap_rows(src + s.low, s.len, target, d.len,
                                     -s.low, sp, -d.low, dp, width, rows, bytes));
}

static int sws_swap_planes(SwsInternal *c, const uint8_t *const src[], const int ss[],
                           int y, int h, uint8_t *const dst[], const int ds[], int bytes)
{
    int rows = h >> c->chrDstVSubSample;
    if (!rows) return h;
    const AVPixFmtDescriptor *fmt = av_pix_fmt_desc_get(c->opts.src_format);
    for (int p = 0; p < 4; p++) {
        if (!src[p] || !dst[p]) continue;
        int sp = (ss[p] / bytes) * bytes, dp = (ds[p] / bytes) * bytes;
        int wanted = FFMIN(FFABS(sp), FFABS(dp));
        if (!wanted) continue;
        int sub = p == 1 || p == 2 ? fmt->log2_chroma_h : 0;
        int active = av_image_get_linesize(c->opts.src_format, c->opts.src_w, p);
        ptrdiff_t offset = (ptrdiff_t)(y >> c->chrDstVSubSample) * dp;
        VivePlaneSpan read = vive_plane_span(rows, sp, wanted);
        VivePlaneSpan written = vive_plane_span(rows, dp, wanted);
        written.low += offset;
        VivePlaneSpan input = vive_frame_plane_span(ff_vive_sws_frame(c, 0), p, src[p],
            vive_plane_span(AV_CEIL_RSHIFT(h, sub), sp, active), read);
        VivePlaneSpan output = vive_frame_plane_span(ff_vive_sws_frame(c, 1), p, dst[p],
            vive_plane_span(AV_CEIL_RSHIFT(c->opts.dst_h, sub), dp, active),
            vive_plane_span_union((VivePlaneSpan){0, 1}, written));
        if (vive_plane_span_covers(input, read) && vive_plane_span_covers(output, written)) {
            sws_swap_window(src[p], sp, dst[p] + offset, dp, wanted / bytes, rows, bytes);
            continue;
        }
        /* Internal padding is part of a raw image's row span. Its physical
         * last row only guarantees the declared pixels. Borrow complete words
         * present in both buffers, preserving the original row order. */
        for (int row = 0; row < rows; row++) {
            ptrdiff_t source = (ptrdiff_t)row * sp, target = offset + (ptrdiff_t)row * dp;
            ptrdiff_t first = FFMAX(0, FFMAX(input.low - source, output.low - target));
            ptrdiff_t end = FFMIN(wanted, FFMIN(input.low + (ptrdiff_t)input.len - source,
                                               output.low + (ptrdiff_t)output.len - target));
            first = FFALIGN(first, bytes);
            end = (end / bytes) * bytes;
            if (first < end)
                sws_swap_window(src[p] + source + first, 0, dst[p] + target + first, 0,
                                (int)((end - first) / bytes), 1, bytes);
        }
    }
    return h;
}
