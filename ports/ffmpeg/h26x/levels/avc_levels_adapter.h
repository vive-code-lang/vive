/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_h26x_levels.h>

const H264LevelDescriptor *ff_h264_guess_level(int profile_idc, int64_t bitrate, int framerate,
                                               int width, int height, int max_dec_frame_buffering)
{
    size_t n = FF_ARRAY_ELEMS(h264_levels);
    uint64_t i;
    if (!vive_h264_level((int64_t)profile_idc, bitrate, (int64_t)framerate, (int64_t)width,
                         (int64_t)height, (int64_t)max_dec_frame_buffering, n, &i) || i == n)
        return NULL;
    return &h264_levels[i];
}
