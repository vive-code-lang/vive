/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_CODEC_ADMISSION_LOCAL
#include VIVE_CODEC_ADMISSION_LOCAL
#else
#include <vive_codec_threads.h>
#endif
#include "libavutil/avassert.h"

static AVCodecContext *ct_ctx(uint64_t word) { return (AVCodecContext *)(uintptr_t)word; }

bool ff_ct_configuration(uint64_t ctx, uint64_t *count, uint64_t *active, uint64_t *requested, uint64_t *low_delay, uint64_t *chunks)
{
    AVCodecContext *c = ct_ctx(ctx);
    *count = (uint32_t)c->thread_count;
    *active = (uint32_t)c->active_thread_type;
    *requested = (uint32_t)c->thread_type;
    *low_delay = !!(c->flags & AV_CODEC_FLAG_LOW_DELAY);
    *chunks = !!(c->flags2 & AV_CODEC_FLAG2_CHUNKS);
    return true;
}
bool ff_ct_capabilities(uint64_t ctx, uint64_t *frame, uint64_t *slice, uint64_t *automatic)
{
    const FFCodec *c = ffcodec(ct_ctx(ctx)->codec);
    *frame = !!(c->p.capabilities & AV_CODEC_CAP_FRAME_THREADS);
    *slice = !!(c->p.capabilities & AV_CODEC_CAP_SLICE_THREADS);
    *automatic = !!(c->caps_internal & FF_CODEC_CAP_AUTO_THREADS);
    return true;
}
bool ff_ct_apply(uint64_t ctx, uint64_t count, uint64_t active)
{
    ct_ctx(ctx)->thread_count = (int32_t)count;
    ct_ctx(ctx)->active_thread_type = (int32_t)active;
    return true;
}
bool ff_ct_warning(uint64_t ctx, uint64_t count, uint64_t maximum)
{
    av_log(ct_ctx(ctx), AV_LOG_WARNING, "Application has requested %d threads. Using a thread count greater than %d is not recommended.\n",
           (int32_t)count, (int)maximum);
    return true;
}
bool ff_ct_start(uint64_t ctx, uint64_t slice, uint64_t *status)
{
    *status = (uint32_t)(slice ? ff_slice_thread_init(ct_ctx(ctx)) : ff_frame_thread_init(ct_ctx(ctx)));
    return true;
}
bool ff_ct_end(uint64_t ctx, uint64_t count, uint64_t frame)
{
    if (frame) ff_frame_thread_free(ct_ctx(ctx), (int32_t)count);
    else ff_slice_thread_free(ct_ctx(ctx));
    return true;
}
bool ff_ct_offset(uint64_t offsets, uint64_t index, uint64_t *offset)
{
    *offset = ((const unsigned *)(uintptr_t)offsets)[index];
    return true;
}
bool ff_ct_completed(uint64_t object, uint64_t at, uint64_t *n)
{
    *n = *(unsigned *)((char *)(uintptr_t)object + at);
    return true;
}
bool ff_ct_save(uint64_t object, uint64_t at, uint64_t count)
{
    *(unsigned *)((char *)(uintptr_t)object + at) = (unsigned)count;
    return true;
}
bool ff_ct_init(uint64_t object, uint64_t at, uint64_t cond, uint64_t *rc)
{
    void *addr = (char *)(uintptr_t)object + at;
    int err = cond ? pthread_cond_init(addr, NULL) : pthread_mutex_init(addr, NULL);
    *rc = (uint32_t)AVERROR(err);
    return true;
}
bool ff_ct_destroy(uint64_t object, uint64_t at, uint64_t cond)
{
    void *addr = (char *)(uintptr_t)object + at;
    if (cond) pthread_cond_destroy(addr);
    else pthread_mutex_destroy(addr);
    return true;
}

av_cold int ff_thread_init(AVCodecContext *ctx)
{
    uint64_t rc;
    av_assert0(vive_codec_threads_start((uintptr_t)ctx, MAX_AUTO_THREADS, &rc));
    return (int32_t)rc;
}
av_cold void ff_thread_free(AVCodecContext *ctx)
{
    av_assert0(vive_codec_threads_release((uintptr_t)ctx));
}
av_cold int ff_pthread_init(void *object, const unsigned offsets[])
{
    uint64_t rc;
    av_assert0(vive_codec_threads_objects((uintptr_t)object, (uintptr_t)offsets, 1, &rc));
    return (int32_t)rc;
}
av_cold void ff_pthread_free(void *object, const unsigned offsets[])
{
    uint64_t rc;
    av_assert0(vive_codec_threads_objects((uintptr_t)object, (uintptr_t)offsets, 0, &rc));
}
