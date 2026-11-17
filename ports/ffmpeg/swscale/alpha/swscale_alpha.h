/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_alpha.h>
#include <overlap_view.h>

typedef struct ViveAlphaSlice {
    const uint8_t *const *src;
    uint8_t *const *dst;
    const int *ss, *ds;
    const AVPixFmtDescriptor *format;
    int lum_w, planes, big, checker;
} ViveAlphaSlice;

bool ff_vive_sws_alpha_bind(uint64_t job, uint64_t plane, uint64_t source_y, uint64_t alpha_y,
                            uint64_t y, uint64_t width, uint64_t pair, uint64_t below)
{
    const ViveAlphaSlice *slice = (void *)(uintptr_t)job;
    const AVPixFmtDescriptor *f = slice->format;
    int packed = !(f->flags & AV_PIX_FMT_FLAG_PLANAR), depth = f->comp[0].depth;
    int unit = depth > 8 ? 2 : 1, lanes = packed ? slice->planes : 1;
    int alpha_plane = packed ? 0 : slice->planes;
    int alpha_offset = packed ? f->comp[slice->planes].offset : 0;
    size_t step = unit * (packed ? lanes + 1 : 1);
    const uint8_t *s = slice->src[plane] + slice->ss[plane] * (ptrdiff_t)source_y;
    const uint8_t *a = slice->src[alpha_plane] + slice->ss[alpha_plane] * (ptrdiff_t)alpha_y + alpha_offset;
    uint8_t *d = slice->dst[plane] + slice->ds[plane] * (ptrdiff_t)y;
    const size_t dn = width * lanes * unit;
    const size_t an = ((pair ? slice->lum_w : width) - 1) * step + unit;
    FFViveOverlapView color = ff_vive_overlap_view(s + (packed && !alpha_offset ? unit : 0),
                                                   (width - 1) * step + lanes * unit, d, dn);
    FFViveOverlapView top = ff_vive_overlap_view(a, an, d, dn);
    FFViveOverlapView next = {0};
    if (below) {
        /* FFmpeg's high-depth working row pitch is measured in whole words. */
        ptrdiff_t pitch = slice->ss[alpha_plane];
        if (unit == 2) pitch &= ~(ptrdiff_t)1;
        next = ff_vive_overlap_view(a + pitch, an, d, dn);
    }
    return vive_sws_alpha_row(color.prefix, color.before, color.suffix, color.after,
                              top.prefix, top.before, top.suffix, top.after,
                              next.prefix, next.before, next.suffix, next.after, d, dn,
                              color.middle, color.shared, top.middle, top.shared, next.middle, next.shared,
                              width, slice->lum_w, y, depth, slice->big, AV_HAVE_BIGENDIAN,
                              lanes, packed, plane, !(f->flags & AV_PIX_FMT_FLAG_RGB),
                              slice->checker, pair, below);
}

static int vive_alpha_composite(SwsInternal *c, const uint8_t *const src[], const int ss[],
                                int y, int rows, uint8_t *const dst[], const int ds[])
{
    const AVPixFmtDescriptor *f = av_pix_fmt_desc_get(c->opts.src_format);
    ViveAlphaSlice slice = {src, dst, ss, ds, f, c->opts.src_w, f->nb_components - 1,
                            !!(f->flags & AV_PIX_FMT_FLAG_BE),
                            c->opts.alpha_blend == SWS_ALPHA_BLEND_CHECKERBOARD};
    av_assert0(vive_sws_alpha_blend((uintptr_t)&slice, slice.lum_w, c->opts.src_h,
                                    y, rows, c->chrSrcW, f->log2_chroma_w, f->log2_chroma_h,
                                    !!(f->flags & AV_PIX_FMT_FLAG_PLANAR), slice.planes));
    return 0;
}
