/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_FRAME_ADAPTER_H
#define VIVE_MKV_FRAME_ADAPTER_H
#include "mkv_frame.h"
#include "libavcodec/defs.h"
#include "libavutil/buffer.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"

bool vmkf_share(uint64_t block, uint64_t *ref)
{
    *ref = (uintptr_t)av_buffer_ref((AVBufferRef *)(uintptr_t)block);
    return *ref != 0;
}

bool vmkf_adopt(uint64_t data, uint64_t span, uint64_t *ref)
{
    *ref = (uintptr_t)av_buffer_create((uint8_t *)(uintptr_t)data, span, NULL, NULL, 0);
    return *ref != 0;
}

bool vmkf_free(uint64_t data)
{
    av_free((void *)(uintptr_t)data);
    return true;
}

static int matroska_frame_buffer(AVBufferRef *block, uint8_t *data, int size, AVBufferRef **out)
{
    uint64_t ref;
    if (!vive_mkv_frame_buffer((uintptr_t)block, (uintptr_t)data, size, AV_INPUT_BUFFER_PADDING_SIZE,
                               out != NULL, &ref))
        return AVERROR(ENOMEM);
    if (out)
        *out = (void *)(uintptr_t)ref;
    return 0;
}
#endif
