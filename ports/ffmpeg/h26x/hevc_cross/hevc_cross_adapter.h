/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_cross.h>

static inline void cross_plane(const int16_t *luma, int16_t *chroma, int side, int scale, int add)
{
    const size_t bytes = (size_t)side * side * sizeof(*luma);
    vive_hevc_cross_apply((const uint8_t *)luma, bytes, (uint8_t *)chroma, bytes,
                          (int64_t)scale, add, HAVE_BIGENDIAN);
}
