/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_THREADFRAME_LOCAL
#include VIVE_THREADFRAME_LOCAL
#else
#include <vive_threadframe.h>
#endif

static ThreadFrame *tf_frame(uint64_t f) { return (ThreadFrame *)(uintptr_t)f; }

bool ff_tf_copy_owners(uint64_t dst, uint64_t src)
{
    tf_frame(dst)->owner[0] = tf_frame(src)->owner[0];
    tf_frame(dst)->owner[1] = tf_frame(src)->owner[1];
    return true;
}
bool ff_tf_bind_owner(uint64_t f, uint64_t ctx)
{
    tf_frame(f)->owner[0] = tf_frame(f)->owner[1] = (AVCodecContext *)(uintptr_t)ctx;
    return true;
}
bool ff_tf_raw_frame(uint64_t f, uint64_t *frame)
{
    *frame = (uintptr_t)tf_frame(f)->f;
    return true;
}
bool ff_tf_retain_frame(uint64_t dst, uint64_t src, uint64_t *rc)
{
    *rc = (uint32_t)av_frame_ref(tf_frame(dst)->f, tf_frame(src)->f);
    return true;
}
bool ff_tf_replace_frame(uint64_t dst, uint64_t src, uint64_t *rc)
{
    *rc = (uint32_t)av_frame_replace(tf_frame(dst)->f, tf_frame(src)->f);
    return true;
}
bool ff_tf_source_progress(uint64_t dst, uint64_t src, uint64_t *present)
{
    av_assert0(!tf_frame(dst)->progress);
    *present = !!tf_frame(src)->progress;
    return true;
}
bool ff_tf_retain_progress(uint64_t dst, uint64_t src)
{
    tf_frame(dst)->progress = av_refstruct_ref(tf_frame(src)->progress);
    return true;
}
bool ff_tf_replace_progress(uint64_t dst, uint64_t src)
{
    av_refstruct_replace(&tf_frame(dst)->progress, tf_frame(src)->progress);
    return true;
}
bool ff_tf_drop_progress(uint64_t f)
{
    av_refstruct_unref(&tf_frame(f)->progress);
    return true;
}
bool ff_tf_release_frame(uint64_t f)
{
    av_frame_unref((AVFrame *)(uintptr_t)f);
    return true;
}
bool ff_tf_raw_buffer(uint64_t ctx, uint64_t f, uint64_t flags, uint64_t *rc)
{
    *rc = (uint32_t)ff_get_buffer((AVCodecContext *)(uintptr_t)ctx, (AVFrame *)(uintptr_t)f, (int)flags);
    return true;
}

int ff_thread_ref_frame(ThreadFrame *dst, const ThreadFrame *src)
{
    uint64_t rc;
    av_assert0(vive_thread_frame_transfer((uintptr_t)dst, (uintptr_t)src, 0, &rc));
    return (int32_t)rc;
}
int ff_thread_replace_frame(ThreadFrame *dst, const ThreadFrame *src)
{
    uint64_t rc;
    av_assert0(vive_thread_frame_transfer((uintptr_t)dst, (uintptr_t)src, 1, &rc));
    return (int32_t)rc;
}

void ff_thread_release_ext_buffer(ThreadFrame *f)
{
    av_assert0(vive_thread_frame_release((uintptr_t)f, HAVE_THREADS));
}

#if !HAVE_THREADS
static int tf_get_direct(AVCodecContext *ctx, void *f, int flags, int extended)
{
    uint64_t rc;
    av_assert0(vive_thread_frame_direct((uintptr_t)ctx, (uintptr_t)f, (uint32_t)flags, extended, &rc));
    return (int32_t)rc;
}

int ff_thread_get_buffer(AVCodecContext *ctx, AVFrame *f, int flags)
{
    return tf_get_direct(ctx, f, flags, 0);
}
int ff_thread_get_ext_buffer(AVCodecContext *ctx, ThreadFrame *f, int flags)
{
    return tf_get_direct(ctx, f, flags, 1);
}
#endif
