/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_swscale_rgb_planes.h"
#include "swscale_avframe_span.h"
#include "libavutil/error.h"
#include "libavutil/avassert.h"
#include "swscale_rgb_split_view.h"
#if ARCH_RISCV && HAVE_RVV
#include "libavutil/riscv/cpu.h"
#endif

static int upsample_plane(const AVFrame *input, const AVFrame *output, int plane, const uint8_t *src,
                          uint8_t *dst, int w, int h, int visible, int ss, int ds, int mmx)
{
    if (w <= 0 || h <= 0)
        return 1;
    VivePlaneSpan s = vive_plane_span(h, ss, w);
    if (mmx && h > 1 && !(w & 15)) {
        /* The last eight-sample vector consumes one right neighbor. */
        s = vive_frame_plane_span(input, plane, src, s, vive_plane_span(h, ss, (size_t)w + 1));
    }
    VivePlaneSpan tight = vive_plane_span(2 * h, ds, visible);
    VivePlaneSpan full = vive_plane_span(2 * h, ds, (size_t)2 * w);
    VivePlaneSpan d = vive_frame_plane_span(output, plane, dst, tight, full);
    FFViveOverlapView view = ff_vive_overlap_view(src + s.low, s.len, dst + d.low, d.len);
    return vive_sws_planar2x(view.prefix, view.before, view.suffix, view.after, dst + d.low, d.len,
                            view.middle, view.shared, w, h, visible, -s.low, -d.low, ss, ds, mmx)
           ? 1 : AVERROR(EINVAL);
}

int ff_vive_planar2x(const uint8_t *src, uint8_t *dst, int w, int h, int ss, int ds, int mmx)
{
    return upsample_plane(NULL, NULL, 0, src, dst, w, h, 2 * w, ss, ds, mmx);
}

static enum FFViveLaneProfile join_profile, split_profile;

#if ARCH_RISCV && HAVE_RVV
#define FF_VIVE_LANE_WORK(profile, width) \
    uint8_t work[(profile) == FF_VIVE_LANE_RVV ? 2 * FFMIN((size_t)(width), 4 * ff_get_rv_vlenb()) : 32]
#else
#define FF_VIVE_LANE_WORK(profile, width) uint8_t work[32]
#endif

static void checked_interleave(const uint8_t *a, const uint8_t *b, uint8_t *d,
                               int w, int h, int as, int bs, int ds)
{
    if (w <= 0 || h <= 0)
        return;
    VivePlaneSpan x = vive_plane_span(h, as, w), y = vive_plane_span(h, bs, w);
    VivePlaneSpan z = vive_plane_span(h, ds, (size_t)2 * w);
    uint8_t *dest = d + z.low;
    FFViveOverlapView u = ff_vive_overlap_view(a + x.low, x.len, dest, z.len);
    FFViveOverlapView v = ff_vive_overlap_view(b + y.low, y.len, dest, z.len);
    if (!u.shared && !v.shared && join_profile != FF_VIVE_LANE_NEON_BE &&
        (h == 1 || (uint64_t)FFABS((int64_t)ds) >= (uint64_t)2 * w)) {
        av_assert0(vive_sws_interleave_bytes(a + x.low, x.len, b + y.low, y.len, dest, z.len,
                                            w, h, -x.low, -y.low, -z.low, as, bs, ds));
        return;
    }
    FF_VIVE_LANE_WORK(join_profile, w);
    av_assert0(vive_sws_lane_join(u.prefix, u.before, u.suffix, u.after, v.prefix, v.before,
                                 v.suffix, v.after, dest, z.len, work, sizeof(work), w, h,
                                 -x.low, -y.low, -z.low, as, bs, ds, u.middle, u.shared,
                                 v.middle, v.shared, join_profile));
}

static void checked_deinterleave(const uint8_t *s, uint8_t *a, uint8_t *b,
                                 int w, int h, int ss, int as, int bs)
{
    if (w <= 0 || h <= 0)
        return;
    VivePlaneSpan x = vive_plane_span(h, ss, (size_t)2 * w);
    VivePlaneSpan y = vive_plane_span(h, as, w), z = vive_plane_span(h, bs, w);
    FFViveSplitView view = ff_vive_split_view(s + x.low, x.len, (FFViveWriteSpan){a + y.low,y.len},
                                              (FFViveWriteSpan){b + z.low,z.len});
    FFViveOverlapView u = view.first, v = view.second;
    if (!u.shared && !v.shared && view.output[1].len && split_profile != FF_VIVE_LANE_NEON_BE) {
        av_assert0(vive_sws_deinterleave_bytes(s + x.low, x.len, a + y.low, y.len, b + z.low, z.len,
                                              w, h, -x.low, -y.low, -z.low, ss, as, bs));
        return;
    }
    FF_VIVE_LANE_WORK(split_profile, w);
    av_assert0(vive_sws_lane_split(u.prefix, u.before, v.prefix, v.before, v.suffix, v.after,
                                  view.output[0].data, view.output[0].len, view.output[1].data,
                                  view.output[1].len, work, sizeof(work), w, h, -x.low,
                                  view.offset[0] - y.low, view.offset[1] - z.low, ss, as, bs,
                                  u.middle, u.shared, v.middle, v.shared, view.region[0],
                                  view.region[1], split_profile));
}

void ff_vive_set_interleave(enum FFViveLaneProfile profile)
{
    join_profile = profile;
    interleaveBytes = checked_interleave;
}

void ff_vive_set_deinterleave(enum FFViveLaneProfile profile)
{
    split_profile = profile;
    deinterleaveBytes = checked_deinterleave;
}
#undef FF_VIVE_LANE_WORK
