/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFV_VVC_PROGRESS_ADAPTER_H
#define FFV_VVC_PROGRESS_ADAPTER_H
#include "vive_vvc_progress.h"

static void free_progress(AVRefStructOpaque unused, void *obj);
static inline FrameProgress *vpg_tracker(uint64_t p) { return (FrameProgress *)(uintptr_t)p; }
static inline VVCProgressListener *vpg_listener(uint64_t p) { return (VVCProgressListener *)(uintptr_t)p; }

bool ff_vpg_frame_tracker(uint64_t frame, uint64_t *tracker)
{
    *tracker = (uintptr_t)((VVCFrame *)(uintptr_t)frame)->progress;
    return true;
}
bool ff_vpg_allocate(uint64_t *tracker)
{
    *tracker = (uintptr_t)av_refstruct_alloc_ext(sizeof(FrameProgress), 0, NULL, free_progress);
    return true;
}
bool ff_vpg_init_lock(uint64_t obj, uint64_t *ready)
{
    FrameProgress *p = vpg_tracker(obj);
    *ready = p->has_lock = !ff_mutex_init(&p->lock, NULL);
    return true;
}
bool ff_vpg_init_condition(uint64_t obj, uint64_t *ready)
{
    FrameProgress *p = vpg_tracker(obj);
    *ready = p->has_cond = !ff_cond_init(&p->cond, NULL);
    return true;
}
bool ff_vpg_release(uint64_t obj)
{
    FrameProgress *p = vpg_tracker(obj);
    av_refstruct_unref(&p);
    return true;
}
bool ff_vpg_destroy_lock(uint64_t p)      { ff_mutex_destroy(&vpg_tracker(p)->lock); return true; }
bool ff_vpg_destroy_condition(uint64_t p) { ff_cond_destroy(&vpg_tracker(p)->cond); return true; }
bool ff_vpg_lock(uint64_t p)              { ff_mutex_lock(&vpg_tracker(p)->lock); return true; }
bool ff_vpg_unlock(uint64_t p)            { ff_mutex_unlock(&vpg_tracker(p)->lock); return true; }
bool ff_vpg_signal(uint64_t p)            { ff_cond_signal(&vpg_tracker(p)->cond); return true; }

bool ff_vpg_published(uint64_t p, uint64_t kind, uint64_t *row)
{
    *row = (int64_t)atomic_load(&vpg_tracker(p)->progress[kind]);
    return true;
}
bool ff_vpg_publish(uint64_t p, uint64_t kind, uint64_t row)
{
    atomic_store(&vpg_tracker(p)->progress[kind], (int)row);
    return true;
}
bool ff_vpg_head_slot(uint64_t p, uint64_t kind, uint64_t *slot)
{
    *slot = (uintptr_t)&vpg_tracker(p)->listener[kind];
    return true;
}
bool ff_vpg_next_slot(uint64_t l, uint64_t *slot)
{
    *slot = (uintptr_t)&vpg_listener(l)->next;
    return true;
}
bool ff_vpg_load_link(uint64_t slot, uint64_t *next)
{
    *next = (uintptr_t)*(VVCProgressListener **)(uintptr_t)slot;
    return true;
}
bool ff_vpg_store_link(uint64_t slot, uint64_t next)
{
    *(VVCProgressListener **)(uintptr_t)slot = vpg_listener(next);
    return true;
}
bool ff_vpg_listener_kind(uint64_t l, uint64_t *kind) { *kind = vpg_listener(l)->vp; return true; }
bool ff_vpg_listener_row(uint64_t l, uint64_t *row) { *row = (int64_t)vpg_listener(l)->y; return true; }
bool ff_vpg_notify(uint64_t l) { vpg_listener(l)->progress_done(vpg_listener(l)); return true; }
#endif
