/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_swscale_rgb_yuv.h"
#include "swscale_avframe_span.h"
#include "shared_rows.h"
#include "libavutil/avassert.h"
#include "libavutil/intreadwrite.h"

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

bool ff_vive_swbgr_read(uint64_t state, uint64_t at, uint64_t *value)
{
    return ff_vive_shared_rows_read((FFViveSharedRows *)(uintptr_t)state, at, value);
}

bool ff_vive_swbgr_put(uint64_t state, uint64_t at, uint64_t value)
{
    return ff_vive_shared_rows_write((FFViveSharedRows *)(uintptr_t)state, 14, at, value);
}

static int bgr_row_present(VivePlaneSpan span, ptrdiff_t row, size_t width)
{
    return width && span.low < row + (ptrdiff_t)width && row < span.low + (ptrdiff_t)span.len;
}

static void ff_vive_bgr_stage(const AVFrame *input, const AVFrame *output,
                              const uint8_t *src, uint8_t *ydst, uint8_t *udst, uint8_t *vdst,
                              int w, int h, int ys, int cs, int ss, const int32_t *matrix, int neon)
{
    size_t tail = neon && (h & 1) ? (size_t)w : 0;
    VivePlaneSpan req_s = bgr_slice_span(h, ss, (size_t)w * 3, tail * 3);
    VivePlaneSpan req_y = bgr_slice_span(h, ys, w, tail);
    VivePlaneSpan s = vive_frame_plane_span(input, 0, src, vive_plane_span(h, ss, 3u * w), req_s);
    VivePlaneSpan y = vive_frame_plane_span(output, 0, ydst, vive_plane_span(h, ys, w), req_y);
    VivePlaneSpan c = vive_plane_span((h + 1) / 2, cs, w / 2);
    int full_s = vive_plane_span_covers(s, req_s), full_y = vive_plane_span_covers(y, req_y);
    int partial_s = !full_s && bgr_row_present(s, (ptrdiff_t)h * ss, 3 * tail);
    int partial_y = !full_y && bgr_row_present(y, (ptrdiff_t)h * ys, tail);
    int edge = partial_s || (full_s && partial_y) ? 3 : full_s ? full_y : 2;

    /* Each native stage reads its coefficients once. Output can alias a
     * caller-supplied matrix, including the C coefficients for the next stage. */
    uint8_t coeffs[48], scratch[48];
    size_t size = neon ? 48 : 9 * sizeof(*matrix);
    const size_t neon_coefficients = 16 * 4 + 16 * 32;
    memcpy(coeffs, (const uint8_t *)matrix + (neon ? neon_coefficients : 0), size);
    if (edge != 3 && vive_sws_bgr24_slice(src + s.low, s.len, ydst + y.low, y.len,
                            udst + c.low, c.len, vdst + c.low, c.len, coeffs, size,
                            w, h, -s.low, -y.low, -c.low, -c.low, ss, ys, cs, neon, HAVE_BIGENDIAN, edge))
        return;

    FFViveBlockSpan planes[] = {{src + s.low, s.len}, {ydst + y.low, y.len},
                                       {udst + c.low, c.len}, {vdst + c.low, c.len}};
    FFViveSharedRows rows;
    uintptr_t state = ff_vive_shared_rows_open(&rows, planes, 14) < 0 ? (uintptr_t)&rows : 0;
    av_assert0(vive_swbgr_stage(rows.data, state ? 0 : rows.len, scratch, sizeof(scratch), coeffs, size,
                               state, w, h, rows.plane[0].at - s.low, rows.plane[1].at - y.low,
                               rows.plane[2].at - c.low, rows.plane[3].at - c.low,
                               ss, ys, cs, cs, HAVE_BIGENDIAN, neon, edge,
                               planes[0].at, planes[0].at + s.len, planes[1].at, planes[1].at + y.len));
    ff_vive_shared_rows_close(&rows, 14);
}

#if ARCH_X86_32 && HAVE_INLINE_ASM && HAVE_EBX_AVAILABLE && HAVE_EBP_AVAILABLE
#include "swscale_bgr_mmx_binding.h"
#endif

typedef struct FFViveBgrJob {
    const AVFrame *input, *output;
    const uint8_t *source;
    uint8_t *y, *u, *v;
    const int32_t *matrix;
    int ss, ys, cs;
} FFViveBgrJob;

bool ff_vive_bgr_convert(uint64_t handle, uint64_t row, uint64_t uoff, uint64_t voff,
                         uint64_t x, uint64_t width, uint64_t height, uint64_t mode)
{
    FFViveBgrJob *job = (FFViveBgrJob *)(uintptr_t)handle;
    const uint8_t *s = job->source + (ptrdiff_t)row * job->ss + 3 * (ptrdiff_t)x;
    uint8_t *y = job->y + (ptrdiff_t)row * job->ys + x;
    uint8_t *u = job->u + (ptrdiff_t)uoff + x / 2, *v = job->v + (ptrdiff_t)voff + x / 2;
#if ARCH_X86_32 && HAVE_INLINE_ASM && HAVE_EBX_AVAILABLE && HAVE_EBP_AVAILABLE
    if (mode == 2) {
        ff_vive_bgr_mmx(job->input, job->output, s, y, u, v, width, height,
                        job->ys, job->cs, job->ss, job->matrix);
        return true;
    }
#endif
    ff_vive_bgr_stage(job->input, job->output, s, y, u, v, width, height,
                      job->ys, job->cs, job->ss, job->matrix, mode);
    return true;
}

static void ff_vive_bgr_run(FFViveBgrJob *job, int w, int h, int vs, int mode)
{
    if (w <= 0 || h <= 0) return;
    VivePlaneSpan available = {0};
    int separate = 0, rows = (h + 1u) / 2, width = w / 2;
    if (vs != job->cs && rows > 1) {
        VivePlaneSpan actual = vive_plane_span(rows, vs, width);
        VivePlaneSpan legacy = vive_plane_span(rows, job->cs, width);
        available = vive_frame_plane_span(job->output, 2, job->v, actual, legacy);
        separate = !vive_plane_span_covers(available, legacy);
    }
    av_assert0(vive_sws_bgr_dispatch((uintptr_t)job, w, h, job->cs, vs, -available.low,
                                    available.len, separate, mode));
}

void ff_vive_bgr24_to_yuv420(const AVFrame *input, const AVFrame *output, const uint8_t *src,
                             uint8_t *y, uint8_t *u, uint8_t *v, int w, int h,
                             int ys, int cs, int ss, const int32_t *matrix, int mode)
{
    FFViveBgrJob job = {input, output, src, y, u, v, matrix, ss, ys, cs};
    ff_vive_bgr_run(&job, w, h, cs, mode);
}

void ff_vive_bgr24_frame(const AVFrame *input, const AVFrame *output, int vs, const uint8_t *src,
                         uint8_t *y, uint8_t *u, uint8_t *v, int w, int h,
                         int ys, int cs, int ss, const int32_t *matrix)
{
    FFViveBgrJob job = {input, output, src, y, u, v, matrix, ss, ys, cs};
    int mode = ff_rgb24toyv12 == ff_rgb24toyv12_c ? 0 : ARCH_AARCH64 ? 1 : 2;
    ff_vive_bgr_run(&job, w, h, vs, mode);
}
