/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_THREADPROGRESS_LOCAL
#include VIVE_THREADPROGRESS_LOCAL
#else
#include <vive_threadframe.h>
#endif

static AVCodecContext *tf_ctx(uint64_t ctx) { return (AVCodecContext *)(uintptr_t)ctx; }
static PerThreadContext *tf_thread(uint64_t p) { return (PerThreadContext *)(uintptr_t)p; }
static FrameThreadContext *tf_parent(uint64_t p) { return (FrameThreadContext *)(uintptr_t)p; }
static ThreadFrame *tf_picture(uint64_t f) { return (ThreadFrame *)(uintptr_t)f; }

bool ff_tf_active(uint64_t ctx, uint64_t *active)
{
    *active = !!(tf_ctx(ctx)->active_thread_type & FF_THREAD_FRAME);
    return true;
}
bool ff_tf_context_hook(uint64_t ctx, uint64_t *hook)
{
    *hook = !!ffcodec(tf_ctx(ctx)->codec)->update_thread_context;
    return true;
}
bool ff_tf_worker(uint64_t ctx, uint64_t *p)
{
    *p = (uintptr_t)tf_ctx(ctx)->internal->thread_ctx;
    return true;
}
bool ff_tf_setting_up(uint64_t p, uint64_t *setup)
{
    *setup = atomic_load(&tf_thread(p)->state) == STATE_SETTING_UP;
    return true;
}
bool ff_tf_lock(uint64_t m) { pthread_mutex_lock((pthread_mutex_t *)(uintptr_t)m); return true; }
bool ff_tf_unlock(uint64_t m) { pthread_mutex_unlock((pthread_mutex_t *)(uintptr_t)m); return true; }
bool ff_tf_broadcast(uint64_t c) { pthread_cond_broadcast((pthread_cond_t *)(uintptr_t)c); return true; }
bool ff_tf_wait(uint64_t c, uint64_t m)
{
    pthread_cond_wait((pthread_cond_t *)(uintptr_t)c, (pthread_mutex_t *)(uintptr_t)m);
    return true;
}
bool ff_tf_buffer_mutex(uint64_t p, uint64_t *m)
{
    *m = (uintptr_t)&tf_thread(p)->parent->buffer_mutex;
    return true;
}
bool ff_tf_progress_sync(uint64_t p, uint64_t *m, uint64_t *c)
{
    *m = (uintptr_t)&tf_thread(p)->progress_mutex;
    *c = (uintptr_t)&tf_thread(p)->progress_cond;
    return true;
}
bool ff_tf_progress_ptr(uint64_t f, uint64_t *ptr)
{
    *ptr = (uintptr_t)tf_picture(f)->progress;
    return true;
}
bool ff_tf_progress_load(uint64_t ptr, uint64_t fld, uint64_t acquire, uint64_t *value)
{
    atomic_int *word = &((ThreadFrameProgress *)(uintptr_t)ptr)->progress[fld];
    *value = (uint32_t)(acquire ? atomic_load_explicit(word, memory_order_acquire)
                                : atomic_load_explicit(word, memory_order_relaxed));
    return true;
}
bool ff_tf_progress_store(uint64_t ptr, uint64_t fld, uint64_t value)
{
    atomic_store_explicit(&((ThreadFrameProgress *)(uintptr_t)ptr)->progress[fld],
                          (int32_t)value, memory_order_release);
    return true;
}
bool ff_tf_owning_worker(uint64_t f, uint64_t fld, uint64_t *p)
{
    *p = (uintptr_t)tf_picture(f)->owner[fld]->internal->thread_ctx;
    return true;
}
bool ff_tf_debug_thread(uint64_t p, uint64_t *debug)
{
    *debug = atomic_load_explicit(&tf_thread(p)->debug_threads, memory_order_relaxed);
    return true;
}
bool ff_tf_trace(uint64_t f, uint64_t ptr, uint64_t fld, uint64_t n, uint64_t waiting)
{
    AVCodecContext *ctx = tf_picture(f)->owner[fld];
    if (waiting)
        av_log(ctx, AV_LOG_DEBUG, "thread awaiting %d field %d from %p\n", (int32_t)n, (int)fld, (void *)(uintptr_t)ptr);
    else
        av_log(ctx, AV_LOG_DEBUG, "%p finished %d field %d\n", (void *)(uintptr_t)ptr, (int32_t)n, (int)fld);
    return true;
}
bool ff_tf_make_progress(uint64_t f, uint64_t *present)
{
    tf_picture(f)->progress = av_refstruct_allocz(sizeof(ThreadFrameProgress));
    *present = !!tf_picture(f)->progress;
    return true;
}
bool ff_tf_init_progress(uint64_t f, uint64_t fld, uint64_t n)
{
    atomic_init(&tf_picture(f)->progress->progress[fld], (int32_t)n);
    return true;
}
bool ff_tf_buffer_log(uint64_t ctx, uint64_t late)
{
    if (late)
        av_log(tf_ctx(ctx), AV_LOG_ERROR, "get_buffer() cannot be called after ff_thread_finish_setup()\n");
    else
        av_log(tf_ctx(ctx), AV_LOG_ERROR, "thread_get_buffer() failed\n");
    return true;
}
bool ff_tf_parent(uint64_t p, uint64_t *parent)
{
    *parent = (uintptr_t)tf_thread(p)->parent;
    return true;
}
bool ff_tf_async_sync(uint64_t p, uint64_t *m, uint64_t *c)
{
    *m = (uintptr_t)&tf_parent(p)->async_mutex;
    *c = (uintptr_t)&tf_parent(p)->async_cond;
    return true;
}
bool ff_tf_async_busy(uint64_t p, uint64_t *held) { *held = tf_parent(p)->async_lock; return true; }
bool ff_tf_async_state(uint64_t p, uint64_t held) { tf_parent(p)->async_lock = (int)held; return true; }
bool ff_tf_check_async(uint64_t p) { av_assert0(tf_parent(p)->async_lock); return true; }
bool ff_tf_hardware(uint64_t ctx, uint64_t *present, uint64_t *threadsafe, uint64_t *asyncsafe)
{
    const AVHWAccel *hw = tf_ctx(ctx)->hwaccel;
    int caps = hw ? ffhwaccel(hw)->caps_internal : 0;
    *present = !!hw;
    *threadsafe = !!(caps & HWACCEL_CAP_THREAD_SAFE);
    *asyncsafe = !!(caps & HWACCEL_CAP_ASYNC_SAFE);
    return true;
}
bool ff_tf_set_threadsafe(uint64_t p, uint64_t safe) { tf_thread(p)->hwaccel_threadsafe = !!safe; return true; }
bool ff_tf_serializing(uint64_t p, uint64_t *busy) { *busy = tf_thread(p)->hwaccel_serializing; return true; }
bool ff_tf_hw_mutex(uint64_t p, uint64_t *m) { *m = (uintptr_t)&tf_parent(p)->hwaccel_mutex; return true; }
bool ff_tf_set_serializing(uint64_t p) { tf_thread(p)->hwaccel_serializing = 1; return true; }
bool ff_tf_set_async(uint64_t p) { tf_thread(p)->async_serializing = 1; return true; }
bool ff_tf_check_stash(uint64_t p) { av_assert0(!tf_parent(p)->stash_hwaccel); return true; }
bool ff_tf_stash(uint64_t ctx, uint64_t p)
{
    tf_parent(p)->stash_hwaccel = tf_ctx(ctx)->hwaccel;
    tf_parent(p)->stash_hwaccel_context = tf_ctx(ctx)->hwaccel_context;
    tf_parent(p)->stash_hwaccel_priv = tf_ctx(ctx)->internal->hwaccel_priv_data;
    return true;
}
bool ff_tf_finished(uint64_t p, uint64_t *done) { *done = atomic_load(&tf_thread(p)->state) == STATE_SETUP_FINISHED; return true; }
bool ff_tf_warn_finished(uint64_t ctx)
{
    av_log(tf_ctx(ctx), AV_LOG_WARNING, "Multiple ff_thread_finish_setup() calls\n");
    return true;
}
bool ff_tf_setup_finished(uint64_t p) { atomic_store(&tf_thread(p)->state, STATE_SETUP_FINISHED); return true; }

static void async_lock(FrameThreadContext *p) { av_assert0(vive_thread_frame_async((uintptr_t)p, 1)); }
static void async_unlock(FrameThreadContext *p) { av_assert0(vive_thread_frame_async((uintptr_t)p, 0)); }

void ff_thread_report_progress(ThreadFrame *f, int n, int field)
{
    av_assert0(vive_thread_frame_progress((uintptr_t)f, (uint32_t)n, field, 0));
}
void ff_thread_await_progress(const ThreadFrame *f, int n, int field)
{
    av_assert0(vive_thread_frame_progress((uintptr_t)f, (uint32_t)n, field, 1));
}
void ff_thread_finish_setup(AVCodecContext *ctx)
{
    av_assert0(vive_thread_frame_finish((uintptr_t)ctx));
}
int ff_thread_can_start_frame(AVCodecContext *ctx)
{
    uint64_t allowed;
    av_assert0(vive_thread_frame_startable((uintptr_t)ctx, &allowed));
    return (int)allowed;
}
int ff_thread_get_buffer(AVCodecContext *ctx, AVFrame *f, int flags)
{
    uint64_t rc;
    av_assert0(vive_thread_frame_get((uintptr_t)ctx, (uintptr_t)f, (uint32_t)flags, &rc));
    return (int32_t)rc;
}
int ff_thread_get_ext_buffer(AVCodecContext *ctx, ThreadFrame *f, int flags)
{
    uint64_t rc;
    av_assert0(vive_thread_frame_get_ext((uintptr_t)ctx, (uintptr_t)f, (uint32_t)flags, (uint32_t)AVERROR(ENOMEM), &rc));
    return (int32_t)rc;
}
