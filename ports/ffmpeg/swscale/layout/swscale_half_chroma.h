/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_HALF_CHROMA_H
#define VIVE_SWSCALE_HALF_CHROMA_H
#include <vive_sws_layout.h>
#include <swscale_avframe_span.h>
#include <swscale_layout_order.h>
#include "libavutil/avassert.h"
#include "libavutil/common.h"

/* The native AArch64 callback samples a second physical row for an odd slice.
 * Padding is available only if the particular input plane owns those bytes.
 * Both writers place an odd slice halfway between destination chroma rows. */
static void sws_halve_chroma(SwsInternal *c, const uint8_t *src, int ss,
                             uint8_t *const dst[], const int ds[], int y, int h, bool vector)
{
    const int w = c->opts.src_w / 2;
    if (!h || !w) return;
    int input_rows = vector ? FFALIGN(h, 2) : h;
    int output_rows = AV_CEIL_RSHIFT(h, 1);
    VivePlaneSpan needed = vive_plane_span(input_rows, ss, (size_t)4 * w);
    VivePlaneSpan guaranteed = vive_plane_span(h, ss, (size_t)2 * c->opts.src_w);
    VivePlaneSpan source = vive_frame_plane_span(ff_vive_sws_frame(c, 0), 1, src, guaranteed, needed);
    bool complete = vive_plane_span_covers(source, needed);
    SwsWordImage image = {0};
    const uint8_t *input = src + source.low;
    image.src[0] = (SwsWordSource){.at = input, .step = 1, .bytes = 1,
                                  .first = (uintptr_t)input, .end = (uintptr_t)input + source.len};
    ptrdiff_t start[2];
    size_t capacity[2];
    for (int k = 0; k < 2; k++) {
        int plane = c->opts.src_format == AV_PIX_FMT_NV42 ? 2 - k : 1 + k;
        ptrdiff_t offset = (ptrdiff_t)y * ds[plane] / 2;
        VivePlaneSpan written = vive_plane_span(output_rows, ds[plane], w);
        written.low += offset;
        VivePlaneSpan whole = vive_plane_span(AV_CEIL_RSHIFT(c->opts.dst_h, 1), ds[plane],
                                              AV_CEIL_RSHIFT(c->opts.dst_w, 1));
        VivePlaneSpan request = vive_plane_span_union((VivePlaneSpan){0, 1}, written);
        VivePlaneSpan allowed = vive_frame_plane_span(ff_vive_sws_frame(c, 1), plane, dst[plane], whole, request);
        uint8_t *base = dst[plane] + allowed.low;
        image.dst[k] = (SwsWordTarget){.at = base, .step = 1, .bytes = 1, .plane = plane,
                                       .first = (uintptr_t)base, .end = (uintptr_t)base + allowed.len};
        start[k] = offset - allowed.low;
        capacity[k] = allowed.len;
        complete &= vive_plane_span_covers(allowed, written);
    }
    int a = image.dst[0].plane, b = image.dst[1].plane;
    if (!complete || sws_layout_shared(&image)) {
        av_assert0(vive_sws_chroma_alias((uintptr_t)&image, w, h, -source.low, ss, source.len,
                                        start[0], ds[a], capacity[0], start[1], ds[b], capacity[1], vector));
    } else {
        for (int k = 0; k < 2; k++) {
            int p = image.dst[k].plane;
            VivePlaneSpan dest = vive_plane_span(output_rows, ds[p], w);
            av_assert0(vive_sws_half_chroma(src + needed.low + k, needed.len - 1,
                                           image.dst[k].at + start[k] + dest.low, dest.len,
                                           -needed.low, ss, -dest.low, ds[p], w, input_rows));
        }
    }
}
#endif
