/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_POOLED_POOL_LOCAL
#include VIVE_POOLED_POOL_LOCAL
#else
#include <vive_progressframe.h>
#endif

static av_cold int progress_frame_pool_init_cb(AVRefStructOpaque, void *);
static void progress_frame_pool_reset_cb(AVRefStructOpaque, void *);
static av_cold void progress_frame_pool_free_entry_cb(AVRefStructOpaque, void *);
static AVCodecContext *pf_ctx(uint64_t h) { return (AVCodecContext *)(uintptr_t)h; }
static ProgressFrame *pf_frame(uint64_t h) { return (ProgressFrame *)(uintptr_t)h; }
static ProgressInternal *pf_owner(uint64_t h) { return (ProgressInternal *)(uintptr_t)h; }

bool ff_pf_check_empty(uint64_t frame)
{
    av_assert1(!pf_frame(frame)->f && !pf_frame(frame)->progress);
    return true;
}
bool ff_pf_consistent(uint64_t frame)
{
    const ProgressFrame *f = pf_frame(frame);
    av_assert1(!!f->f == !!f->progress);
    av_assert1(!f->progress || f->progress->f == f->f);
    return true;
}
bool ff_pf_check_live(uint64_t frame)
{
    const ProgressFrame *f = pf_frame(frame);
    av_assert1(f->progress && f->f && f->f == f->progress->f);
    return true;
}
bool ff_pf_acquire(uint64_t ctx, uint64_t frame, uint64_t *owner)
{
    ProgressFrame *f = pf_frame(frame);
    f->progress = av_refstruct_pool_get(pf_ctx(ctx)->internal->progress_frame_pool);
    *owner = (uintptr_t)f->progress;
    return true;
}
bool ff_pf_image(uint64_t owner, uint64_t *native)
{
    *native = (uintptr_t)pf_owner(owner)->f;
    return true;
}
bool ff_pf_frame_image(uint64_t frame, uint64_t *native)
{
    *native = (uintptr_t)pf_frame(frame)->f;
    return true;
}
bool ff_pf_install(uint64_t frame, uint64_t native)
{
    pf_frame(frame)->f = (AVFrame *)(uintptr_t)native;
    return true;
}
bool ff_pf_retain(uint64_t dst, uint64_t src)
{
    pf_frame(dst)->progress = av_refstruct_ref(pf_frame(src)->progress);
    return true;
}
bool ff_pf_release(uint64_t frame)
{
    av_refstruct_unref(&pf_frame(frame)->progress);
    return true;
}
bool ff_pf_request_buffer(uint64_t ctx, uint64_t native, uint64_t flags, uint64_t *rc)
{
    *rc = (uint32_t)ff_thread_get_buffer(pf_ctx(ctx), (AVFrame *)(uintptr_t)native, (int32_t)flags);
    return true;
}
bool ff_pf_threaded(uint64_t ctx, uint64_t *mode)
{
    *mode = pf_ctx(ctx)->active_thread_type & FF_THREAD_FRAME;
    return true;
}
bool ff_pf_begin(uint64_t owner, uint64_t mode, uint64_t *rc)
{
    *rc = (uint32_t)ff_thread_progress_init(&pf_owner(owner)->progress, (int32_t)mode);
    return true;
}
bool ff_pf_reset(uint64_t owner)
{
    ff_thread_progress_reset(&pf_owner(owner)->progress);
    return true;
}
bool ff_pf_destroy(uint64_t owner)
{
    ff_thread_progress_destroy(&pf_owner(owner)->progress);
    return true;
}
bool ff_pf_new_image(uint64_t owner, uint64_t *present)
{
    pf_owner(owner)->f = av_frame_alloc();
    *present = !!pf_owner(owner)->f;
    return true;
}
bool ff_pf_reset_image(uint64_t owner)
{
    av_frame_unref(pf_owner(owner)->f);
    return true;
}
bool ff_pf_free_image(uint64_t owner)
{
    av_frame_free(&pf_owner(owner)->f);
    return true;
}
bool ff_pf_uses_pool(uint64_t ctx, uint64_t *yes)
{
    *yes = !!(ffcodec(pf_ctx(ctx)->codec)->caps_internal & FF_CODEC_CAP_USES_PROGRESSFRAMES);
    return true;
}
bool ff_pf_create_pool(uint64_t ctx, uint64_t *present)
{
    AVCodecContext *c = pf_ctx(ctx);
    c->internal->progress_frame_pool = av_refstruct_pool_alloc_ext(sizeof(ProgressInternal),
            AV_REFSTRUCT_POOL_FLAG_FREE_ON_INIT_ERROR, c, progress_frame_pool_init_cb,
            progress_frame_pool_reset_cb, progress_frame_pool_free_entry_cb, NULL);
    *present = !!c->internal->progress_frame_pool;
    return true;
}

int ff_progress_frame_alloc(AVCodecContext *ctx, ProgressFrame *f)
{
    uint64_t rc;
    av_assert0(vive_pooled_picture_alloc((uintptr_t)ctx, (uintptr_t)f, (uint32_t)AVERROR(ENOMEM), &rc));
    return (int32_t)rc;
}
int ff_progress_frame_get_buffer(AVCodecContext *ctx, ProgressFrame *f, int flags)
{
    uint64_t rc;
    av_assert0(vive_pooled_picture_buffer((uintptr_t)ctx, (uintptr_t)f, (uint32_t)flags,
                                         (uint32_t)AVERROR(ENOMEM), &rc));
    return (int32_t)rc;
}
void ff_progress_frame_ref(ProgressFrame *dst, const ProgressFrame *src)
{
    av_assert0(vive_pooled_picture_ref((uintptr_t)dst, (uintptr_t)src));
}
void ff_progress_frame_unref(ProgressFrame *f) { av_assert0(vive_pooled_picture_unref((uintptr_t)f)); }
void ff_progress_frame_replace(ProgressFrame *dst, const ProgressFrame *src)
{
    av_assert0(vive_pooled_picture_replace((uintptr_t)dst, (uintptr_t)src));
}
void ff_progress_frame_report(ProgressFrame *f, int n) { ff_thread_progress_report(&f->progress->progress,n); }
void ff_progress_frame_await(const ProgressFrame *f, int n) { ff_thread_progress_await(&f->progress->progress,n); }

static av_cold int progress_frame_pool_init_cb(AVRefStructOpaque opaque, void *owner)
{
    uint64_t rc;
    av_assert0(vive_pooled_picture_start((uintptr_t)opaque.nc, (uintptr_t)owner, (uint32_t)AVERROR(ENOMEM), &rc));
    return (int32_t)rc;
}
static void progress_frame_pool_reset_cb(AVRefStructOpaque unused, void *owner)
{
    av_assert0(vive_pooled_picture_finish((uintptr_t)owner, 0));
}
static av_cold void progress_frame_pool_free_entry_cb(AVRefStructOpaque unused, void *owner)
{
    av_assert0(vive_pooled_picture_finish((uintptr_t)owner, 1));
}
static av_cold int pf_open(AVCodecContext *ctx)
{
    uint64_t rc;
    av_assert0(vive_pooled_pictures_open((uintptr_t)ctx, (uint32_t)AVERROR(ENOMEM), &rc));
    return (int32_t)rc;
}
