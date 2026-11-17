/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_ARM_PLANES_H
#define VIVE_SWS_ARM_PLANES_H
#include <string.h>
#include <swscale_avframe_span.h>
#include "libavutil/intreadwrite.h"

typedef struct SwsArmPlane {
    uint8_t *origin;
    int stride;
    ptrdiff_t start;
    VivePlaneSpan span;
} SwsArmPlane;

typedef struct SwsArmPlanes {
    SwsArmPlane src[4], dst[4];
} SwsArmPlanes;

/* The caller supplies the active raw image or slice. An AVBufferRef may
 * additionally cover the last half of a two-row kernel or a slice offset. */
static SwsArmPlane ff_vive_arm_plane(const AVFrame *frame, int p, const uint8_t *origin, int stride,
                                     ptrdiff_t start, int raw_rows, size_t active,
                                     int target_rows, size_t target_bytes)
{
    VivePlaneSpan visible = vive_plane_span(raw_rows, stride, active);
    VivePlaneSpan wanted = vive_plane_span(target_rows, stride, target_bytes);
    wanted.low += start;
    wanted = vive_plane_span_union((VivePlaneSpan){0, 1}, wanted);
    return (SwsArmPlane){(uint8_t *)origin, stride, start, vive_frame_plane_span(frame, p, origin, visible, wanted)};
}

static int ff_vive_arm_extent(const SwsArmPlane *plane, uint64_t row, uint64_t x, unsigned count,
                              uint8_t **at, unsigned *first)
{
    int64_t pos = (int64_t)plane->start + (int64_t)row * plane->stride + (int64_t)x;
    int64_t lo = FFMAX(pos, plane->span.low);
    int64_t hi = FFMIN(pos + count, (int64_t)plane->span.low + plane->span.len);
    if (hi <= lo) return 0;
    *at = plane->origin + (ptrdiff_t)lo;
    *first = lo - pos;
    return hi - lo;
}

/* Fixed-size host loads and stores preserve aliasing between independently
 * described FFmpeg planes. All sampling, channel order and arithmetic are Surface. */
bool ff_vive_arm_read(uint64_t job, uint64_t plane, uint64_t row, uint64_t x, uint64_t count,
                      uint64_t *word, uint64_t *mask)
{
    const SwsArmPlane *p = &((const SwsArmPlanes *)(uintptr_t)job)->src[plane];
    uint8_t data[8] = {0}, *at;
    unsigned first = 0;
    int n = ff_vive_arm_extent(p, row, x, count, &at, &first);
    if (n) memcpy(data + first, at, n);
    *word = AV_RL64(data);
    *mask = ((1U << n) - 1) << first;
    return true;
}

bool ff_vive_arm_write(uint64_t job, uint64_t plane, uint64_t row, uint64_t x, uint64_t word, uint64_t count)
{
    const SwsArmPlane *p = &((const SwsArmPlanes *)(uintptr_t)job)->dst[plane];
    uint8_t data[8], *at;
    unsigned first;
    int n = ff_vive_arm_extent(p, row, x, count, &at, &first);
    if (n) {
        AV_WL64(data, word);
        memcpy(at, data + first, n);
    }
    return true;
}
#endif
