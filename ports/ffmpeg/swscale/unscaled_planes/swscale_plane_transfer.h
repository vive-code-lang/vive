/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/imgutils.h"
#include <vive_sws_unscaled_planes.h>
#include <swscale_avframe_span.h>
#include <overlap_view.h>

static void vive_copy_plane_window(const uint8_t *src, VivePlaneSpan in, int sp,
                                   uint8_t *dst, VivePlaneSpan out, int dp, int width, int rows)
{
    uint8_t *target = dst + out.low;
    FFViveOverlapView v = ff_vive_overlap_view(src + in.low, in.len, target, out.len);
    av_assert0(vive_sws_plane_copy(v.prefix, v.before, v.suffix, v.after, target, out.len,
                                   v.middle, v.shared, -in.low, sp, -out.low, dp, width, rows));
}

void ff_copyPlane(const uint8_t *src, int sp, int y, int rows, int width, uint8_t *dst, int dp)
{
    if (!rows) return;
    av_assert0(rows > 0);
    vive_copy_plane_window(src, vive_plane_span(rows, sp, width), sp, dst + (ptrdiff_t)y * dp,
                           vive_plane_span(rows, dp, width), dp, width, rows);
}

static void fillPlane(uint8_t *dst, int pitch, int width, int rows, int y, uint8_t value)
{
    if (!rows) return;
    VivePlaneSpan span = vive_plane_span(rows, pitch, width);
    av_assert0(vive_sws_plane_fill(dst + (ptrdiff_t)y * pitch + span.low, span.len, -span.low,
                                  pitch, width, rows, value));
}
