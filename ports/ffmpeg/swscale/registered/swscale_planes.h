/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale.h>
#include <overlap_view.h>
#include <swscale_plane_span.h>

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
    av_assert0(vive_sws_copy_plane(src + s.low, s.len, dst + d.low, d.len,
                                  -s.low, ss, -d.low, ds, width, rows));
}

/* FFmpeg's pixel descriptor supplies plane, channel order and sample spacing.
 * One lane describes an RGB channel or either interleaved chroma channel. */
static void vive_component(const uint8_t *src, int ss, int spacing,
                           uint8_t *dst, int ds, int step, int width, int rows)
{
    VivePlaneSpan s = vive_plane_span(rows, ss, (size_t)(width - 1) * spacing + 1);
    VivePlaneSpan d = vive_plane_span(rows, ds, (size_t)(width - 1) * step + 1);
    av_assert0(vive_sws_copy_lane(src + s.low, s.len, dst + d.low, d.len,
                                 -s.low, ss, spacing, -d.low, ds, step, width, rows));
}

static int vive_unscaled_components(SwsInternal *c, const uint8_t *const src[],
                                    const int ss[], int y, int rows,
                                    uint8_t *const dst[], const int ds[])
{
    const AVPixFmtDescriptor *from = av_pix_fmt_desc_get(c->opts.src_format);
    const AVPixFmtDescriptor *to = av_pix_fmt_desc_get(c->opts.dst_format);
    const uint8_t opaque = UINT8_MAX;
    int first = 0, width = c->opts.src_w, count = rows, chroma_rows = 1;
    if (!count)
        return 0;
    if (!(from->flags & AV_PIX_FMT_FLAG_RGB)) {
        vive_copy_plane(src[0], ss[0], y, rows, width, dst[0], ds[0]);
        width = c->chrSrcW;
        count = AV_CEIL_RSHIFT(rows, from->log2_chroma_h);
        chroma_rows = 1 << from->log2_chroma_h;
        first = 1;
    }
    for (int i = first; i < to->nb_components; i++) {
        const AVComponentDescriptor *d = &to->comp[i];
        /* Bottom-up odd-height slices can start between two chroma rows.
         * FFmpeg halves the signed byte displacement for each plane. */
        uint8_t *out = dst[d->plane] + ((ptrdiff_t)y * ds[d->plane]) / chroma_rows + d->offset;
        if (i < from->nb_components) {
            const AVComponentDescriptor *s = &from->comp[i];
            vive_component(src[s->plane] + s->offset, ss[s->plane], s->step,
                           out, ds[d->plane], d->step, width, count);
        } else {
            vive_component(&opaque, 0, 0, out, ds[d->plane], d->step, width, count);
        }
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
