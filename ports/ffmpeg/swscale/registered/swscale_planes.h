/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale.h>
#include <overlap_view.h>
#include <swscale_plane_span.h>

static bool vive_byte_components(enum AVPixelFormat format)
{
    return format == AV_PIX_FMT_RGB24 || format == AV_PIX_FMT_BGR24 ||
           format == AV_PIX_FMT_RGBA || format == AV_PIX_FMT_BGRA ||
           format == AV_PIX_FMT_ARGB || format == AV_PIX_FMT_ABGR;
}

static void vive_copy_plane(const uint8_t *src, int ss, int y, int rows,
                            int width, uint8_t *dst, int ds)
{
    if (rows <= 0 || width <= 0)
        return;
    dst += (ptrdiff_t)y * ds;
    if (src == dst && ss == ds)
        return;
    VivePlaneSpan s = vive_plane_span(rows, ss, width);
    VivePlaneSpan d = vive_plane_span(rows, ds, width);
    uint8_t *target = dst + d.low;
    FFViveOverlapView v = ff_vive_overlap_view(src + s.low, s.len, target, d.len);
    av_assert0(vive_sws_copy_plane(v.prefix, v.before, v.suffix, v.after, target, d.len,
                                  v.middle, v.shared, -s.low, ss, -d.low, ds, width, rows));
}

/* FFmpeg's pixel descriptor supplies plane, channel order and sample spacing.
 * One lane describes an RGB channel or either interleaved chroma channel. */
static void vive_component(const uint8_t *src, int ss, int spacing,
                           uint8_t *dst, int ds, int step, int width, int rows)
{
    VivePlaneSpan s = vive_plane_span(rows, ss, (size_t)(width - 1) * spacing + 1);
    VivePlaneSpan d = vive_plane_span(rows, ds, (size_t)(width - 1) * step + 1);
    av_assert0(vive_sws_copy_lane(src + s.low, s.len, dst + d.low, d.len, -s.low, ss, spacing,
                                  -d.low, ds, step, width, rows));
}

typedef struct ViveByteLane {
    const uint8_t *src;
    uint8_t *dst;
    int sp, dp, ss, ds, dest_plane;
    uintptr_t read_lo, read_hi, write_lo, write_hi;
} ViveByteLane;

bool ff_vive_sws_transfer_channel(uint64_t h, uint64_t index, uint64_t y, uint64_t x)
{
    const ViveByteLane *p = &((const ViveByteLane *)(uintptr_t)h)[index];
    uint8_t value = p->src ? p->src[(ptrdiff_t)y * p->sp + (ptrdiff_t)x * p->ss] : 255;
    p->dst[(ptrdiff_t)y * p->dp + (ptrdiff_t)x * p->ds] = value;
    return true;
}

static void vive_lane_extent(const uint8_t *origin, int pitch, int step, int width, int rows,
                             uintptr_t *first, uintptr_t *end)
{
    VivePlaneSpan s = vive_plane_span(rows, pitch, (size_t)(width - 1) * step + 1);
    *first = (uintptr_t)(origin + s.low);
    *end = *first + s.len;
}

static int vive_unscaled_components(SwsInternal *c, const uint8_t *const src[], const int ss[],
                                    int y, int rows, uint8_t *const dst[], const int ds[])
{
    const AVPixFmtDescriptor *from = av_pix_fmt_desc_get(c->opts.src_format);
    const AVPixFmtDescriptor *to = av_pix_fmt_desc_get(c->opts.dst_format);
    const uint8_t opaque = UINT8_MAX;
    int first = 0, width = c->opts.src_w, height = rows, sub = 1;
    if (!rows) return 0;
    int rgb = !!(from->flags & AV_PIX_FMT_FLAG_RGB);
    if (!rgb) {
        vive_copy_plane(src[0], ss[0], y, rows, width, dst[0], ds[0]);
        width = c->chrSrcW;
        height = AV_CEIL_RSHIFT(rows, from->log2_chroma_h);
        sub = 1 << from->log2_chroma_h;
        first = 1;
    }
    ViveByteLane planes[4] = {0};
    for (int i = first; i < to->nb_components; i++) {
        ViveByteLane *p = &planes[i];
        const AVComponentDescriptor *d = &to->comp[i];
        p->dest_plane = d->plane;
        p->dp = ds[d->plane];
        p->ds = d->step;
        p->dst = dst[d->plane] + (ptrdiff_t)y * p->dp / sub + d->offset;
        vive_lane_extent(p->dst, p->dp, p->ds, width, height, &p->write_lo, &p->write_hi);
        if (i < from->nb_components) {
            const AVComponentDescriptor *s = &from->comp[i];
            p->src = src[s->plane] + s->offset;
            p->sp = ss[s->plane];
            p->ss = s->step;
            vive_lane_extent(p->src, p->sp, p->ss, width, height, &p->read_lo, &p->read_hi);
        }
    }
    int overlap = 0;
    for (int i = first; i < to->nb_components; i++) {
        const ViveByteLane *w = &planes[i];
        for (int j = first; j < to->nb_components; j++) {
            const ViveByteLane *v = &planes[j];
            overlap |= v->src && w->write_lo < v->read_hi && v->read_lo < w->write_hi;
            overlap |= w->dest_plane != v->dest_plane && w->write_lo < v->write_hi && v->write_lo < w->write_hi;
        }
    }
    if (!overlap) {
        for (int i = first; i < to->nb_components; i++) {
            const ViveByteLane *p = &planes[i];
            vive_component(p->src ? p->src : &opaque, p->sp, p->ss, p->dst, p->dp, p->ds, width, height);
        }
    } else if (rgb) {
        int pack = !(to->flags & AV_PIX_FMT_FLAG_PLANAR);
        const AVComponentDescriptor *ch = pack ? to->comp : from->comp;
        int alpha_first = pack && to->nb_components == 4 && !ch[3].offset;
        av_assert0(vive_sws_rgb_overlap((uintptr_t)planes, width, height, to->nb_components,
                                       ch[0].offset, ch[2].offset, alpha_first));
    } else {
        int pack = to->comp[1].plane == to->comp[2].plane;
        const AVComponentDescriptor *ch = pack ? to->comp : from->comp;
        int lane = ch[1].offset < ch[2].offset ? 1 : 2;
        const ViveByteLane *a = &planes[lane], *b = &planes[3 - lane];
        if (pack)
            interleaveBytes(a->src, b->src, a->dst, width, height, a->sp, b->sp, a->dp);
        else
            deinterleaveBytes(a->src, a->dst, b->dst, width, height, a->sp, a->dp, b->dp);
    }
    return rows;
}

static void vive_palette(const uint8_t *src, uint8_t *dst, int width,
                         const uint8_t *palette, int channels)
{
    if (width <= 0)
        return;
    size_t size = (size_t)width * channels;
    FFViveOverlapView s = ff_vive_overlap_view(src, width, dst, size);
    FFViveOverlapView p = ff_vive_overlap_view(palette, 4 * 256, dst, size);
    av_assert0(vive_sws_unpack_palette(s.prefix, s.before, s.suffix, s.after,
                                      p.prefix, p.before, p.suffix, p.after, dst, size,
                                      s.middle, s.shared, p.middle, p.shared, width, channels));
}
