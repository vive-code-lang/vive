/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_decode_exports.h"

static size_t wv_plane_capacity(AVFrame *frame, unsigned channel)
{
    uint8_t *data = frame->extended_data[channel];
    AVBufferRef *ref = data ? av_frame_get_plane_buffer(frame, channel) : NULL;
    if (!ref || frame->linesize[0] < 0)
        return 0;
    uintptr_t offset = (uintptr_t)data - (uintptr_t)ref->data;
    return offset <= ref->size ? FFMIN(ref->size - offset, (size_t)frame->linesize[0]) : 0;
}
