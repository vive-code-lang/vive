/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AUDIO_MIX_PLANES_H
#define VIVE_AUDIO_MIX_PLANES_H

#include "libavutil/common.h"
#include "libavutil/frame.h"

/* FFmpeg's DSP works in groups of 16 samples. Borrow only the tail lanes
 * actually backed by every participating plane, including a caller's slices. */
static inline size_t mix_plane_bytes(AVFrame *const frames[], int count, int plane,
                                     size_t live, size_t width)
{
    size_t bytes = FFALIGN(live, 16 * width);
    for (int i = 0; i < count && bytes > live; ++i) {
        AVFrame *frame = frames[i];
        AVBufferRef *buffer = av_frame_get_plane_buffer(frame, plane);
        if (!buffer)
            return live;
        size_t offset = frame->extended_data[plane] - buffer->data;
        bytes = FFMIN(bytes, buffer->size - offset);
    }
    return bytes & ~(width - 1);  /* binary32 or binary64 */
}

#endif
