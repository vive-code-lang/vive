/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_swscale_yuvpack.h"
#include "swscale_avframe_span.h"
#include "overlap_view.h"

static VivePlaneSpan pack_vector_span(VivePlaneSpan span, unsigned before, unsigned after)
{
    return (VivePlaneSpan){span.low - before, span.len + before + after};
}

static int pack_422_planes(const AVFrame *input, const AVFrame *output,
                           const uint8_t *y, const uint8_t *u, const uint8_t *v, uint8_t *dst,
                           int width, int height, int ys, int cs, int vs, int ds,
                           int rows_per_chroma, int uyvy, int group)
{
    uint64_t pairs;
    if (!vive_sws_422_pairs(width, group, &pairs))
        return AVERROR(EINVAL);
    if (height <= 0 || !pairs)
        return height;

    int ch = rows_per_chroma == 2 ? (height + 1) / 2 : height;
    int cw = (width + 1) / 2;
    VivePlaneSpan full_y = vive_plane_span(height, ys, 2 * pairs);
    VivePlaneSpan full_u = vive_plane_span(ch, cs, pairs);
    VivePlaneSpan full_v = vive_plane_span(ch, vs, pairs);
    VivePlaneSpan full_d = vive_plane_span(height, ds, 4 * pairs);
    uint64_t alignment = 0;
    if (group == 16) {
        full_y = pack_vector_span(full_y, 15, 15);
        full_u = pack_vector_span(full_u, 15, 0);
        full_v = pack_vector_span(full_v, 15, 0);
        full_d = pack_vector_span(full_d, 15, 0);
        alignment = ((uintptr_t)y & 15) | (((uintptr_t)u & 15) << 4) |
                    (((uintptr_t)v & 15) << 8) | (((uintptr_t)dst & 15) << 12);
    }
    VivePlaneSpan yy = vive_frame_plane_span(input, 0, y, vive_plane_span(height, ys, width), full_y);
    VivePlaneSpan uu = vive_frame_plane_span(input, 1, u, vive_plane_span(ch, cs, cw), full_u);
    VivePlaneSpan vv = vive_frame_plane_span(input, 2, v, vive_plane_span(ch, vs, cw),
                                            vive_plane_span_union(full_v, full_u));
    VivePlaneSpan dd = vive_frame_plane_span(output, 0, dst, vive_plane_span(height, ds, 4ULL * cw), full_d);
    uint8_t *d = dst + dd.low;
    FFViveOverlapView a = ff_vive_overlap_view(y + yy.low, yy.len, d, dd.len);
    FFViveOverlapView b = ff_vive_overlap_view(u + uu.low, uu.len, d, dd.len);
    FFViveOverlapView c = ff_vive_overlap_view(v + vv.low, vv.len, d, dd.len);
    int full = vive_plane_span_covers(yy, full_y) && vive_plane_span_covers(uu, full_u) &&
               vive_plane_span_covers(vv, full_u) && vive_plane_span_covers(dd, full_d);

    return vive_sws_pack_422(a.prefix, a.before, a.suffix, a.after, b.prefix, b.before, b.suffix, b.after,
                             c.prefix, c.before, c.suffix, c.after, d, dd.len, a.middle, a.shared,
                             b.middle, b.shared, c.middle, c.shared, width, height, -yy.low, -uu.low,
                             -vv.low, -dd.low, ys, cs, vs, ds, rows_per_chroma, uyvy, group, HAVE_BIGENDIAN, full, alignment)
           ? height : AVERROR(EINVAL);
}

void ff_vive_yuv_pack422(const uint8_t *y, const uint8_t *u, const uint8_t *v, uint8_t *dst,
                         int width, int height, int ys, int cs, int ds,
                         int rows_per_chroma, int uyvy, int group)
{
    pack_422_planes(NULL, NULL, y, u, v, dst, width, height, ys, cs, cs, ds, rows_per_chroma, uyvy, group);
}

#if ARCH_X86
static inline void yv12toyuy2_c(const uint8_t *, const uint8_t *, const uint8_t *, uint8_t *,
                                int, int, int, int, int);
#endif

int ff_vive_pack422_slice(SwsInternal *c, const uint8_t *const src[], const int ss[],
                          int y, int h, uint8_t *const dst[], const int ds[], int vertical, int uyvy, int group)
{
    if (!group) {
        group = HAVE_FAST_64BIT ? 2 : 1;
#if ARCH_X86
        if (yv12toyuy2 != yv12toyuy2_c)
            group = 8;
#endif
    }
    return pack_422_planes(ff_vive_sws_frame(c, 0), ff_vive_sws_frame(c, 1), src[0], src[1], src[2],
                           dst[0] + (ptrdiff_t)y * ds[0], c->opts.src_w, h, ss[0], ss[1],
                           ss[2], ds[0], vertical, uyvy, group);
}
