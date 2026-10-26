/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_DISC_PAYLOAD_H
#define VIVE_DISC_PAYLOAD_H
#include "disc_exports.h"
#include "libavutil/frame.h"

/* AVFrame data may be offset inside its owning AVBufferRef. */
static inline bool disc_frame_span(const AVFrame *frame, const uint8_t *data, size_t size)
{
    AVBufferRef *buf = av_frame_get_plane_buffer(frame, 0);
    uintptr_t at = (uintptr_t)data;
    return buf && at >= (uintptr_t)buf->data && at - (uintptr_t)buf->data <= buf->size &&
           size <= buf->size - (at - (uintptr_t)buf->data);
}
#endif
