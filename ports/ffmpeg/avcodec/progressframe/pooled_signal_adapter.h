/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_POOLED_SIGNAL_LOCAL
#include VIVE_POOLED_SIGNAL_LOCAL
#else
#include <vive_progressframe.h>
#endif

#include <atomic_progress.h>
#include "libavutil/avassert.h"
static ThreadProgress *vp_signal(uint64_t h) { return (ThreadProgress *)(uintptr_t)h; }

bool ff_vp_initialize(uint64_t progress, uint64_t value)
{
    atomic_init(&vp_signal(progress)->progress, (int32_t)value);
    return true;
}
bool ff_vp_mode(uint64_t progress, uint64_t *mode)
{
    *mode = vp_signal(progress)->init;
    return true;
}
bool ff_vp_save_mode(uint64_t progress, uint64_t mode)
{
    vp_signal(progress)->init = (unsigned)mode;
    return true;
}
bool ff_vp_init_sync(uint64_t progress, uint64_t *rc)
{
    #if HAVE_THREADS
    *rc = (uint32_t)ff_pthread_init(vp_signal(progress), thread_progress_offsets);
    #else
    *rc = 0;
    #endif
    return true;
}
bool ff_vp_destroy_sync(uint64_t progress)
{
    #if HAVE_THREADS
    ff_pthread_free(vp_signal(progress), thread_progress_offsets);
    #endif
    return true;
}

av_cold int ff_thread_progress_init(ThreadProgress *p, int mode)
{
    uint64_t rc;
    av_assert0(vive_pooled_progress_init((uintptr_t)p, (uint32_t)mode, HAVE_THREADS, &rc));
    return (int32_t)rc;
}
av_cold void ff_thread_progress_destroy(ThreadProgress *p)
{
    av_assert0(vive_pooled_progress_destroy((uintptr_t)p, HAVE_THREADS));
}
void ff_thread_progress_reset(ThreadProgress *p)
{
    av_assert0(vive_pooled_progress_reset((uintptr_t)p));
}
static void vp_step(const ThreadProgress *p, int n, int wait)
{
    av_assert0(vive_pooled_progress_step((uintptr_t)&p->progress, (uint32_t)n, wait,
                                        (uintptr_t)&p->progress_mutex, (uintptr_t)&p->progress_cond));
}
void ff_thread_progress_report(ThreadProgress *p, int n) { vp_step(p,n,0); }
void ff_thread_progress_await(const ThreadProgress *p, int n) { vp_step(p,n,1); }
