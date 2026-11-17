/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_FILTER_FILTER_LOCAL
#include VIVE_FILTER_FILTER_LOCAL
#else
#include <vive_filter_threads.h>
#endif
#include "libavutil/avassert.h"

#include <filter_job.h>
static AVFilterContext *fj_ctx(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static const ViveFilterJob *fj_job(uint64_t h) { return (const ViveFilterJob *)(uintptr_t)h; }

bool ff_fj_invoke(uint64_t job, uint64_t index, uint64_t count, uint64_t *result)
{
    const ViveFilterJob *j = fj_job(job);
    *result = (uint32_t)j->action(j->ctx, j->arg, (int32_t)index, (int32_t)count);
    return true;
}
bool ff_fj_results(uint64_t job, uint64_t *ptr)
{
    *ptr = (uintptr_t)fj_job(job)->results;
    return true;
}
bool ff_fj_store(uint64_t ptr, uint64_t index, uint64_t value)
{
    ((int *)(uintptr_t)ptr)[index] = (int32_t)value;
    return true;
}
bool ff_fj_capable(uint64_t ctx, uint64_t *yes)
{
    *yes = !!(fj_ctx(ctx)->filter->flags & AVFILTER_FLAG_SLICE_THREADS);
    return true;
}
bool ff_fj_permitted(uint64_t ctx, uint64_t *yes)
{
    AVFilterContext *c = fj_ctx(ctx);
    *yes = !!(c->thread_type & c->graph->thread_type & AVFILTER_THREAD_SLICE);
    return true;
}
bool ff_fj_executor(uint64_t ctx, uint64_t *yes)
{
    *yes = !!fffiltergraph(fj_ctx(ctx)->graph)->thread_execute;
    return true;
}
bool ff_fj_bind(uint64_t ctx, uint64_t enabled)
{
    AVFilterContext *c = fj_ctx(ctx);
    c->thread_type = enabled ? AVFILTER_THREAD_SLICE : 0;
    if (enabled) fffilterctx(c)->execute = fffiltergraph(c->graph)->thread_execute;
    return true;
}

static int default_execute(AVFilterContext *ctx, avfilter_action_func *action, void *arg, int *ret, int count)
{
    const ViveFilterJob call = {ctx, action, arg, ret};
    av_assert0(vive_filter_jobs_serial((uintptr_t)&call, (uint32_t)count));
    return 0;
}
