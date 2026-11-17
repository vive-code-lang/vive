/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_CODEC_SLICE_LOCAL
#include VIVE_CODEC_SLICE_LOCAL
#else
#include <vive_codec_threads.h>
#endif
#include "libavutil/avassert.h"

#include "libavutil/internal.h"

typedef struct SliceCall {
    AVCodecContext *ctx;
    action_func *first;
    action_func2 *indexed;
    main_func *main;
    void *arg;
    int *results;
    int count, size;
} SliceCall;
static AVCodecContext *sc_ctx(uint64_t word) { return (AVCodecContext *)(uintptr_t)word; }
static const SliceCall *sc_call(uint64_t word) { return (const SliceCall *)(uintptr_t)word; }
static int sc_execute(AVCodecContext *, action_func *, void *, int *, int, int);
static int sc_execute2(AVCodecContext *, action_func2 *, void *, int *, int);
static void sc_main(void *priv)
{
    AVCodecContext *ctx = priv;
    SliceThreadContext *p = ctx->internal->thread_ctx;
    p->mainfunc(ctx);
}
static void sc_worker(void *ctx, int index, int lane, int nb_jobs, int nb_threads)
{
    av_assert0(vive_codec_slice_job((uintptr_t)ctx, (uint32_t)index, (uint32_t)lane));
}

bool ff_sc_state(uint64_t ctx, uint64_t *count, uint64_t *height, uint64_t *active)
{
    AVCodecContext *c = sc_ctx(ctx);
    *count = (uint32_t)c->thread_count;
    *height = (uint32_t)c->height;
    *active = !!(c->active_thread_type & FF_THREAD_SLICE);
    return true;
}
bool ff_sc_count(uint64_t ctx, uint64_t count) { sc_ctx(ctx)->thread_count = (int32_t)count; return true; }
bool ff_sc_inactive(uint64_t ctx) { sc_ctx(ctx)->active_thread_type = 0; return true; }
bool ff_sc_cpus(uint64_t *count) { *count = (uint32_t)av_cpu_count(); return true; }
bool ff_sc_alloc(uint64_t ctx, uint64_t *allocated)
{
    sc_ctx(ctx)->internal->thread_ctx = av_mallocz(sizeof(SliceThreadContext));
    *allocated = !!sc_ctx(ctx)->internal->thread_ctx;
    return true;
}
bool ff_sc_main_capable(uint64_t ctx, uint64_t *yes)
{
    *yes = !!(ffcodec(sc_ctx(ctx)->codec)->caps_internal & FF_CODEC_CAP_SLICE_THREAD_HAS_MF);
    return true;
}
bool ff_sc_create(uint64_t ctx, uint64_t count, uint64_t main, uint64_t *result)
{
    AVCodecContext *c = sc_ctx(ctx);
    SliceThreadContext *pool = c->internal->thread_ctx;
    *result = (uint32_t)avpriv_slicethread_create(&pool->thread, c, sc_worker, main ? sc_main : NULL, (int)count);
    return true;
}
bool ff_sc_callbacks(uint64_t ctx)
{
    sc_ctx(ctx)->execute = sc_execute;
    sc_ctx(ctx)->execute2 = sc_execute2;
    return true;
}
bool ff_sc_free_pool(uint64_t ctx)
{
    SliceThreadContext *p = sc_ctx(ctx)->internal->thread_ctx;
    avpriv_slicethread_free(&p->thread);
    return true;
}
bool ff_sc_free(uint64_t ctx) { av_freep(&sc_ctx(ctx)->internal->thread_ctx); return true; }
bool ff_sc_parameters(uint64_t call, uint64_t *ctx, uint64_t *jobs)
{
    const SliceCall *a = sc_call(call);
    *ctx = (uintptr_t)a->ctx;
    *jobs = (uint32_t)a->count;
    return true;
}
bool ff_sc_save_indexed(uint64_t call, uint64_t main)
{
    const SliceCall *a = sc_call(call);
    SliceThreadContext *p = a->ctx->internal->thread_ctx;
    p->func2 = a->indexed;
    if (main) p->mainfunc = a->main;
    return true;
}
bool ff_sc_default(uint64_t call, uint64_t *result)
{
    const SliceCall *a = sc_call(call);
    *result = (uint32_t)avcodec_default_execute(a->ctx, a->first, a->arg, a->results, a->count, a->size);
    return true;
}
bool ff_sc_save(uint64_t call)
{
    const SliceCall *a = sc_call(call);
    SliceThreadContext *p = a->ctx->internal->thread_ctx;
    p->job_size = a->size;
    p->args = a->arg;
    p->func = a->first;
    p->rets = a->results;
    return true;
}
bool ff_sc_main(uint64_t ctx, uint64_t *present)
{
    SliceThreadContext *p = sc_ctx(ctx)->internal->thread_ctx;
    *present = !!p->mainfunc;
    return true;
}
bool ff_sc_execute(uint64_t ctx, uint64_t jobs, uint64_t main)
{
    SliceThreadContext *p = sc_ctx(ctx)->internal->thread_ctx;
    avpriv_slicethread_execute(p->thread, (int)jobs, !!main);
    return true;
}
bool ff_sc_worker_parameters(uint64_t ctx, uint64_t *pool, uint64_t *first, uint64_t *size)
{
    SliceThreadContext *c = sc_ctx(ctx)->internal->thread_ctx;
    *pool = (uintptr_t)c;
    *first = !!c->func;
    *size = (uint32_t)c->job_size;
    return true;
}
bool ff_sc_action(uint64_t ctx, uint64_t pool, uint64_t offset, uint64_t *result)
{
    SliceThreadContext *p = (SliceThreadContext *)(uintptr_t)pool;
    *result = (uint32_t)p->func(sc_ctx(ctx), FF_PTR_ADD((char *)p->args, (int32_t)offset));
    return true;
}
bool ff_sc_indexed(uint64_t ctx, uint64_t pool, uint64_t index, uint64_t lane, uint64_t *result)
{
    SliceThreadContext *p = (SliceThreadContext *)(uintptr_t)pool;
    *result = (uint32_t)p->func2(sc_ctx(ctx), p->args, (int)index, (int)lane);
    return true;
}
bool ff_sc_result_buffer(uint64_t pool, uint64_t *address)
{
    *address = (uintptr_t)((SliceThreadContext *)(uintptr_t)pool)->rets;
    return true;
}

static int sc_dispatch(const SliceCall *call, unsigned kind)
{
    uint64_t rc;
    av_assert0(vive_codec_slice_execute((uintptr_t)call, kind, &rc));
    return (int32_t)rc;
}
static int sc_execute(AVCodecContext *ctx, action_func *action, void *arg, int *ret, int n, int size)
{
    const SliceCall call = {ctx, action, NULL, NULL, arg, ret, n, size};
    return sc_dispatch(&call, 0);
}
static int sc_execute2(AVCodecContext *ctx, action_func2 *action, void *arg, int *ret, int n)
{
    const SliceCall call = {ctx, NULL, action, NULL, arg, ret, n, 0};
    return sc_dispatch(&call, 1);
}
int ff_slice_thread_execute_with_mainfunc(AVCodecContext *ctx, action_func2 *action,
                                          main_func *main, void *arg, int *ret, int n)
{
    const SliceCall call = {ctx, NULL, action, main, arg, ret, n, 0};
    return sc_dispatch(&call, 2);
}
av_cold int ff_slice_thread_init(AVCodecContext *ctx)
{
    uint64_t rc;
    av_assert0(vive_codec_slice_init((uintptr_t)ctx, MAX_AUTO_THREADS, (uint32_t)AVERROR(ENOMEM), &rc));
    return (int32_t)rc;
}
av_cold void ff_slice_thread_free(AVCodecContext *ctx)
{
    av_assert0(vive_codec_slice_free((uintptr_t)ctx));
}
