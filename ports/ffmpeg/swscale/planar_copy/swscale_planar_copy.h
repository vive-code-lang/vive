/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sws_planar_copy.h>
#include <swscale_plane_span.h>
#include <overlap_view.h>

static int sws_blit_planar(SwsInternal *c, const uint8_t *const src[], const int ss[],
                           int y, int h, uint8_t *const dst[], const int ds[])
{
    enum AVPixelFormat sf = c->opts.src_format, df = c->opts.dst_format;
    const AVPixFmtDescriptor *from = av_pix_fmt_desc_get(sf), *to = av_pix_fmt_desc_get(df);
    bool quant = isNBPS(sf) || isNBPS(df) || is16BPS(sf) != is16BPS(df);
    int sbig = !!(from->flags & AV_PIX_FMT_FLAG_BE), dbig = !!(to->flags & AV_PIX_FMT_FLAG_BE);
    for (int p = 0; p < 4 && dst[p]; p++) {
        bool chroma = p == 1 || p == 2;
        int width = chroma ? AV_CEIL_RSHIFT(c->opts.src_w, c->chrDstHSubSample) : c->opts.src_w;
        int start = chroma ? AV_CEIL_RSHIFT(y, c->chrDstVSubSample) : y;
        int rows = chroma ? AV_CEIL_RSHIFT(h, c->chrDstVSubSample) : h;
        uint8_t *out = dst[p] + (ptrdiff_t)start * ds[p];
        if (p == 1 && isSemiPlanarYUV(df)) width *= 2;
        if (!rows || !width || (p == 1 && to->nb_components < 3)) continue;
        bool missing = !src[p] || (p == 1 && from->nb_components < 3) || (p == 3 && from->nb_components <= 3);
        if (missing) {
            int bytes = is16BPS(df) || isNBPS(df) ? 2 : 1;
            int depth = bytes == 2 ? to->comp[p].depth : 8;
            VivePlaneSpan d = vive_plane_span(rows, ds[p], (size_t)width * bytes);
            av_assert0(vive_sws_fill_plane(out + d.low, d.len, -d.low, ds[p], width, rows,
                                          bytes, depth, p == 3, dbig));
        } else if (quant) {
            const AVComponentDescriptor *a = &from->comp[p], *b = &to->comp[p];
            int as = a->depth == 8 ? 1 : 2, bs = b->depth == 8 ? 1 : 2;
            int sp = (ss[p] / as) * as, dp = (ds[p] / bs) * bs;
            VivePlaneSpan s = vive_plane_span(rows, sp, (size_t)width * as);
            VivePlaneSpan d = vive_plane_span(rows, dp, (size_t)width * bs);
            FFViveOverlapView v = ff_vive_overlap_view(src[p] + s.low, s.len, out + d.low, d.len);
            av_assert0(vive_sws_quantize_plane(v.prefix, v.before, v.suffix, v.after, out + d.low, d.len,
                                               v.middle, v.shared, -s.low, sp, -d.low, dp, width, rows,
                                               a->depth, a->shift, sbig, b->depth, b->shift, dbig,
                                               chroma || (!c->opts.src_range && p == 0),
                                               c->opts.dither == SWS_DITHER_NONE, AV_HAVE_BIGENDIAN,
                                               HAVE_FAST_64BIT ? 4 : 2));
        } else {
            int bytes = 1, elements = width;
            if (sbig != dbig && is16BPS(sf) && is16BPS(df)) bytes = 2;
            else if (sbig != dbig && isFloat(sf) && isFloat(df)) bytes = 4;
            else if (!(ss[p] == width && ds[p] == width)) {
                if (is16BPS(sf) && is16BPS(df)) elements *= 2;
                else if (from->comp[0].depth == 1) elements >>= 3;
            }
            if (!elements || (bytes == 1 && src[p] == out && ss[p] == ds[p])) continue;
            VivePlaneSpan s = vive_plane_span(rows, ss[p], (size_t)elements * bytes);
            VivePlaneSpan d = vive_plane_span(rows, ds[p], (size_t)elements * bytes);
            FFViveOverlapView v = ff_vive_overlap_view(src[p] + s.low, s.len, out + d.low, d.len);
            av_assert0(vive_sws_copy_active(v.prefix, v.before, v.suffix, v.after, out + d.low, d.len,
                                           v.middle, v.shared, -s.low, ss[p], -d.low, ds[p], elements, rows,
                                           bytes == 1 ? 0 : bytes));
        }
    }
    return h;
}
