/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_SCALED_ADAPTER_H
#define VIVE_VVC_SCALED_ADAPTER_H
#include <vive_vvc_scaled_filters.h>
#include <vive_scaled_plane_span.h>

static inline void ff_vive_scaled_predict(uint8_t *dst, ptrdiff_t ds, const uint8_t *src, ptrdiff_t ss,
    int src_height, int x, int y, int dx, int dy, int width, int height, const int8_t *hf, const int8_t *vf,
    int chroma, int depth, int pixels, int denom, int weight, int offset)
{
    const unsigned unit = depth == 8 ? 1 : 2, taps = chroma ? 4 : 8, before = taps / 2 - 1;
    const unsigned x_phase = (unsigned)x & 1023, y_phase = (unsigned)y & 1023;
    const unsigned last = (x_phase + (uint64_t)(width - 1) * dx) >> 10;
    const size_t table_bytes = (16U << chroma) * taps;
    uint16_t ring[MAX_PB_SIZE * 8];
    const uint8_t *first = src - before * ss - before * unit;
    const VivePlaneSpan input = vive_plane_span(src_height + taps - 1, ss, (last + taps) * unit);
    const VivePlaneSpan output = vive_plane_span(height, ds, width * (pixels ? unit : 2));
    av_assert0(vive_vvc_scaled_predict(first + input.low, input.len,
        (const uint8_t *)hf, table_bytes, (const uint8_t *)vf, table_bytes,
        (uint8_t *)ring, sizeof(ring), dst + output.low, output.len,
        -input.low, -output.low, ss, ds, x_phase, y_phase, dx, dy, width, height, chroma,
        depth, HAVE_BIGENDIAN, pixels, denom, weight, offset));
}
#endif
