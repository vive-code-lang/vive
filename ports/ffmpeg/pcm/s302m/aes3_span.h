/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_AES3_SPAN_H
#define VIVE_AES3_SPAN_H
#include <inttypes.h>
#include "aes3_exports.h"
#include "libavcodec/avcodec.h"
#ifdef VIVE_S302M_TESTS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#endif

static bool aes3_frame_span(const AVFrame *frame, size_t bytes)
{
    AVBufferRef *buf = av_frame_get_plane_buffer(frame, 0);
    uintptr_t data = (uintptr_t)frame->data[0];
    if (!buf || data < (uintptr_t)buf->data)
        return false;
    size_t offset = data - (uintptr_t)buf->data;
    return offset <= buf->size && bytes <= buf->size - offset;
}

static size_t aes3_capacity(size_t length, const char *direction)
{
#ifdef VIVE_S302M_TESTS
    const char *shorten = getenv("VIVE_AES3_NARROW");
    if (shorten && !strcmp(shorten, direction) && length)
        return length - 1;
#endif
    return length;
}
#endif
