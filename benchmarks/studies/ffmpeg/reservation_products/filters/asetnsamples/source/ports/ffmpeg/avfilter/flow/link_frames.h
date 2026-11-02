/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_LINK_FRAMES_H
#define VIVE_FFMPEG_LINK_FRAMES_H
#include <stdbool.h>
#include <stdint.h>

#ifdef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
static inline bool ff_vive_link_received(int value, AVFrame *frame, uint64_t *address, uint64_t *code)
{
    if (value > 0) {
        *address = (uintptr_t)frame;
        return true;
    }
    *code = (int64_t)value;
    return false;
}

static inline bool ff_vive_link_take(uint64_t input, uint64_t *address, uint64_t *code)
{
    AVFrame *frame = NULL;
    int ret = ff_inlink_consume_frame((AVFilterLink *)(uintptr_t)input, &frame);
    return ff_vive_link_received(ret, frame, address, code);
}

static inline bool ff_vive_link_take_samples(uint64_t input, uint64_t n, uint64_t *address, uint64_t *code)
{
    AVFrame *frame = NULL;
    int ret = ff_inlink_consume_samples((AVFilterLink *)(uintptr_t)input, (int)n, (int)n, &frame);
    return ff_vive_link_received(ret, frame, address, code);
}

static inline bool ff_vive_link_audio_buffer(uint64_t output, uint64_t n, uint64_t *address, uint64_t *code)
{
    AVFrame *frame = ff_get_audio_buffer((AVFilterLink *)(uintptr_t)output, (int)n);
    return ff_vive_link_received(frame ? 1 : AVERROR(ENOMEM), frame, address, code);
}

static inline bool ff_vive_link_send(uint64_t output, uint64_t address, uint64_t *code)
{
    *code = (int64_t)ff_filter_frame((AVFilterLink *)(uintptr_t)output, (AVFrame *)(uintptr_t)address);
    return true;
}

static inline bool ff_vive_link_release(uint64_t address)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)address;
    av_frame_free(&frame);
    return true;
}
#else
bool ff_vive_link_take(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_link_take_samples(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_link_audio_buffer(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_link_send(uint64_t, uint64_t, uint64_t *);
bool ff_vive_link_release(uint64_t);
#endif
#endif
