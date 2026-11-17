/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_swscale_rgb_yuv.h"
#include "swscale_avframe_span.h"

/* NEON converts the first sixteen-pixel groups in two-row blocks. An odd
 * last block reads the next source row and writes the same luma prefix.
 * The scalar tail stays on the last real row. Include only touched bytes. */
static VivePlaneSpan bgr_slice_span(int rows, int stride, size_t width, size_t tail)
{
    VivePlaneSpan span = vive_plane_span(rows, stride, width);
    if (tail) {
        ptrdiff_t next = (ptrdiff_t)rows * stride;
        ptrdiff_t end = FFMAX(span.low + (ptrdiff_t)span.len, next + (ptrdiff_t)tail);
        span.low = FFMIN(span.low, next);
        span.len = (size_t)(end - span.low);
    }
    return span;
}

int ff_vive_bgr24_to_yuv420(const AVFrame *input, const AVFrame *output, const uint8_t *src, uint8_t *ydst, uint8_t *udst, uint8_t *vdst,
                            int width, int height, int ys, int cs, int ss,
                            const int32_t *rgb2yuv, int neon)
{
    int w = width & ~1;
    if (height <= 0 || w <= 0)
        return 1;
    size_t tail = neon && (height & 1) ? (size_t)(w & ~15) : 0;
    VivePlaneSpan req_s = bgr_slice_span(height, ss, (size_t)w * 3, tail * 3);
    VivePlaneSpan req_y = bgr_slice_span(height, ys, w, tail);
    VivePlaneSpan s = vive_frame_plane_span(input, 0, src, vive_plane_span(height, ss, 3u * w), req_s);
    VivePlaneSpan y = vive_frame_plane_span(output, 0, ydst, vive_plane_span(height, ys, w), req_y);
    VivePlaneSpan c = vive_plane_span((height + 1) / 2, cs, w / 2);
    int read_next = s.len == req_s.len, write_next = y.len == req_y.len;
    int edge = read_next ? write_next : 2;
    if (vive_sws_bgr24_slice(src + s.low, s.len, ydst + y.low, y.len,
                            udst + c.low, c.len, vdst + c.low, c.len,
                            (const uint8_t *)rgb2yuv, 9 * sizeof(*rgb2yuv),
                            w, height, -s.low, -y.low, -c.low, -c.low,
                            ss, ys, cs, neon, HAVE_BIGENDIAN, edge))
        return 1;
    if (!tail)
        return 0;
    /* The FFmpeg scalar writer accepts wider application-supplied weights.
     * Preserve the selected native writer for these, supplying its two-row
     * ABI with known source bounds and two separate luma outputs. */
    if (height > 1)
        ff_rgb24toyv12(src, ydst, udst, vdst, w, height - 1, ys, cs, ss, rgb2yuv);
    src  += (ptrdiff_t)(height - 1) * ss;
    ydst += (ptrdiff_t)(height - 1) * ys;
    udst += (ptrdiff_t)(height / 2) * cs;
    vdst += (ptrdiff_t)(height / 2) * cs;
    for (int x = 0; x < tail; x += 16) {
        uint8_t pair[32];
        ff_rgb24toyv12(src + 3 * x, pair, udst + x / 2, vdst + x / 2,
                       16, 2, 16, cs, read_next ? ss : 0, rgb2yuv);
        memcpy(ydst + x, pair, 16);
        if (read_next && write_next)
            memcpy(ydst + ys + x, pair + 16, 16);
    }
    if (w > tail)
        ff_rgb24toyv12_c(src + 3 * tail, ydst + tail, udst + tail / 2, vdst + tail / 2,
                        w - tail, 1, ys, cs, ss, rgb2yuv);
    return 1;
}

static void ff_vive_bgr24_rows(const AVFrame *input, const AVFrame *output, const uint8_t *src,
                         uint8_t *y, uint8_t *u, uint8_t *v, int w, int h,
                         int ys, int cs, int ss, const int32_t *matrix)
{
    int portable = ff_rgb24toyv12 == ff_rgb24toyv12_c;
    if ((portable || ARCH_AARCH64) &&
        ff_vive_bgr24_to_yuv420(input, output, src, y, u, v, w, h, ys, cs, ss, matrix, !portable))
        return;
    ff_rgb24toyv12(src, y, u, v, w, h, ys, cs, ss, matrix);
}

void ff_vive_bgr24_frame(const AVFrame *input, const AVFrame *output, int vs, const uint8_t *src,
                         uint8_t *y, uint8_t *u, uint8_t *v, int w, int h,
                         int ys, int cs, int ss, const int32_t *matrix)
{
    int rows = (h + 1) / 2, width = w / 2;
    if (vs != cs && rows > 1) {
        VivePlaneSpan actual = vive_plane_span(rows, vs, width);
        VivePlaneSpan legacy = vive_plane_span(rows, cs, width);
        VivePlaneSpan available = vive_frame_plane_span(output, 2, v, actual, legacy);
        if (!vive_plane_span_covers(available, legacy)) {
            /* The native writer takes a single chroma pitch. Bind each pair
             * separately when a legacy V address leaves its actual plane. */
            for (int row = 0; row < h; row += 2) {
                ptrdiff_t cr = row / 2, vp = cr * cs;
                if (!vive_plane_span_covers(available, (VivePlaneSpan){vp, width}))
                    vp = cr * vs;
                ff_vive_bgr24_rows(input, output, src + (ptrdiff_t)row * ss,
                                   y + (ptrdiff_t)row * ys, u + cr * cs, v + vp,
                                   w, FFMIN(h - row, 2), ys, cs, ss, matrix);
            }
            return;
        }
    }
    ff_vive_bgr24_rows(input, output, src, y, u, v, w, h, ys, cs, ss, matrix);
}
