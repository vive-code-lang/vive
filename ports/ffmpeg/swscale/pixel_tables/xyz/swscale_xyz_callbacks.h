/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <overlap_view.h>
#include <plane_span.h>
#include <vive_swscale_xyz.h>

static void sws_xyz_transform(const SwsColorXform *xf, int big, int grouped, uint8_t *dst,
                              int ds, const uint8_t *src, int ss, int w, int h)
{
    if (!w || !h)
        return;
    size_t active = (size_t)w * 6;
    VivePlaneSpan in = vive_plane_span(h, ss, active), out = vive_plane_span(h, ds, active);
    uint8_t pending[8 * sizeof(uint64_t)];
    FFViveOverlapView v = ff_vive_overlap_view(src + in.low, in.len, dst + out.low, out.len);
    av_assert0(vive_sws_xyz_transform(v.prefix, v.before, v.suffix, v.after, dst + out.low, out.len,
                                     (const uint8_t *)xf->gamma.in, 4096 * sizeof(uint16_t),
                                     (const uint8_t *)xf->gamma.out, 65536 * sizeof(uint16_t),
                                     (const uint8_t *)xf->mat, sizeof(xf->mat), pending, sizeof(pending),
                                     v.middle, v.shared, -in.low, -out.low, ss, ds, w, h,
                                     big, HAVE_BIGENDIAN, grouped));
}

#define SWS_XYZ_CALLBACK(name, xform, format, grouped) \
static void name(const SwsInternal *c, uint8_t *dst, int ds, const uint8_t *src, int ss, int w, int h) \
{ sws_xyz_transform(&c->xform, isBE(c->opts.format), grouped, dst, ds, src, ss, w, h); }

SWS_XYZ_CALLBACK(xyz12Torgb48_c, xyz2rgb, src_format, 0)
SWS_XYZ_CALLBACK(rgb48Toxyz12_c, rgb2xyz, dst_format, 0)
#if ARCH_AARCH64
SWS_XYZ_CALLBACK(sws_xyz_grouped, xyz2rgb, src_format, 1)
#endif
#undef SWS_XYZ_CALLBACK
