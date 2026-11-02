/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_VOLUME_PLANE_H
#define VIVE_FFMPEG_VOLUME_PLANE_H
#include <string.h>
#include "libavutil/error.h"
#include "libavutil/intreadwrite.h"
#include "volume_vive.h"

extern bool vive_volume_s16le_copy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);

/* FFmpeg S16 is native-endian; the Vive entry takes one mutable LE plane. */
static int vive_volume_plane(uint8_t *dst, const uint8_t *src, size_t samples, int gain)
{
    uint64_t written;
    if (samples > SIZE_MAX / 2)
        return AVERROR(EINVAL);
    size_t bytes = samples * 2;
    if (HAVE_BIGENDIAN) {
        for (size_t i = 0; i < bytes; i += 2)
            AV_WL16(dst + i, AV_RN16(src + i));
    } else if (dst != src) {
        if (!vive_volume_s16le_copy(src, bytes, dst, bytes, gain, &written) || written != bytes)
            return AVERROR_EXTERNAL;
        return 0;
    }
    if (!vive_volume_s16le(dst, bytes, gain, &written) || written != bytes)
        return AVERROR_EXTERNAL;
    if (HAVE_BIGENDIAN) {
        for (size_t i = 0; i < bytes; i += 2)
            AV_WN16(dst + i, AV_RL16(dst + i));
    }
    return 0;
}
#endif
