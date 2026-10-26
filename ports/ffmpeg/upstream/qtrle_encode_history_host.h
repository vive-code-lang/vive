/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_QTRLE_ENCODE_HISTORY_HOST_H
#define VIVE_QTRLE_ENCODE_HISTORY_HOST_H
#include "libavutil/frame.h"
#include "qtrle_encode_vive.h"
#include <stdbool.h>
#include <stdint.h>
typedef struct QtreHistorySlot {
    AVFrame *previous;
    AVFrame *spare;
} QtreHistorySlot;

bool ff_qtre_new(uint64_t slot, uint64_t *previous, uint64_t *spare);
bool ff_qtre_take(uint64_t slot, uint64_t *previous, uint64_t *spare);
bool ff_qtre_put(uint64_t slot, uint64_t previous, uint64_t spare);
bool ff_qtre_ref(uint64_t spare, uint64_t picture, uint64_t *why);
bool ff_qtre_clear(uint64_t previous, uint64_t *empty);
bool ff_qtre_free(uint64_t handle);

/* FFmpeg owns descriptor allocation and reference counting. Vive owns the
 * two descriptors while the context slot is empty, and restores both on exit. */
bool ff_qtre_new(uint64_t slot, uint64_t *previous, uint64_t *spare)
{
    QtreHistorySlot *s = (void *)(uintptr_t)slot;
    if (s->previous || s->spare)
        return false;
    AVFrame *p = av_frame_alloc(), *e = av_frame_alloc();
    if (!p || !e) {
        av_frame_free(&p);
        av_frame_free(&e);
        return false;
    }
    *previous = (uintptr_t)p;
    *spare = (uintptr_t)e;
    return true;
}

bool ff_qtre_take(uint64_t slot, uint64_t *previous, uint64_t *spare)
{
    QtreHistorySlot *s = (void *)(uintptr_t)slot;
    if (!s->previous || !s->spare)
        return false;
    *previous = (uintptr_t)s->previous;
    *spare = (uintptr_t)s->spare;
    s->previous = s->spare = NULL;
    return true;
}

bool ff_qtre_put(uint64_t slot, uint64_t previous, uint64_t spare)
{
    QtreHistorySlot *s = (void *)(uintptr_t)slot;
    s->previous = (void *)(uintptr_t)previous;
    s->spare = (void *)(uintptr_t)spare;
    return true;
}

bool ff_qtre_ref(uint64_t spare, uint64_t picture, uint64_t *why)
{
    int ret = av_frame_ref((void *)(uintptr_t)spare, (void *)(uintptr_t)picture);
    if (ret < 0) {
        *why = (uint64_t)-(int64_t)ret;
        return false;
    }
    return true;
}

bool ff_qtre_clear(uint64_t previous, uint64_t *empty)
{
    av_frame_unref((void *)(uintptr_t)previous);
    *empty = previous;
    return true;
}

bool ff_qtre_free(uint64_t handle)
{
    AVFrame *frame = (void *)(uintptr_t)handle;
    av_frame_free(&frame);
    return true;
}

#endif
