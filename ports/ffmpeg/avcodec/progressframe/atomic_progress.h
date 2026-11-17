/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ATOMIC_PROGRESS_H
#define VIVE_FFMPEG_ATOMIC_PROGRESS_H
#include "progress_atomic_api.h"
#include <stdatomic.h>
#include "libavutil/thread.h"

bool ff_vp_load(uint64_t word, uint64_t acquire, uint64_t *value)
{
    atomic_int *p = (atomic_int *)(uintptr_t)word;
    *value = (uint32_t)(acquire ? atomic_load_explicit(p, memory_order_acquire)
                                : atomic_load_explicit(p, memory_order_relaxed));
    return true;
}
bool ff_vp_publish(uint64_t word, uint64_t value)
{
    atomic_store_explicit((atomic_int *)(uintptr_t)word, (int32_t)value, memory_order_release);
    return true;
}
bool ff_vp_lock(uint64_t m) { ff_mutex_lock((AVMutex *)(uintptr_t)m); return true; }
bool ff_vp_unlock(uint64_t m) { ff_mutex_unlock((AVMutex *)(uintptr_t)m); return true; }
bool ff_vp_broadcast(uint64_t c) { ff_cond_broadcast((AVCond *)(uintptr_t)c); return true; }
bool ff_vp_wait(uint64_t c, uint64_t m)
{
    ff_cond_wait((AVCond *)(uintptr_t)c, (AVMutex *)(uintptr_t)m);
    return true;
}
#endif
