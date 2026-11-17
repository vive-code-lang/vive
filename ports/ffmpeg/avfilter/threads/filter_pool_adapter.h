/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_FILTER_POOL_LOCAL
#include VIVE_FILTER_POOL_LOCAL
#else
#include <vive_filter_threads.h>
#endif
#include "libavutil/avassert.h"

#include <filter_job.h>
typedef struct FilterWorkers { AVSliceThread *pool; ViveFilterJob call; } FilterWorkers;
static FFFilterGraph *ft_graph(uint64_t h) { return (FFFilterGraph *)(uintptr_t)h; }
static void ft_job(void *priv, int index, int lane, int count, int active)
{
    FilterWorkers *w = priv;
    av_assert0(vive_filter_job_run((uintptr_t)&w->call, (uint32_t)index, (uint32_t)count));
}
static int ft_execute(AVFilterContext *ctx, avfilter_action_func *action, void *arg, int *ret, int n)
{
    const ViveFilterJob call = {ctx, action, arg, ret};
    av_assert0(vive_filter_pool_dispatch((uintptr_t)&call, (uint32_t)n));
    return 0;
}

bool ff_ft_threads(uint64_t graph, uint64_t *count)
{
    *count = (uint32_t)ft_graph(graph)->p.nb_threads;
    return true;
}
bool ff_ft_allocate(uint64_t graph, uint64_t *present)
{
    FFFilterGraph *g = ft_graph(graph);
    g->thread = av_mallocz(sizeof(FilterWorkers));
    *present = !!g->thread;
    return true;
}
bool ff_ft_create(uint64_t graph, uint64_t count, uint64_t *actual)
{
    FilterWorkers *w = ft_graph(graph)->thread;
    *actual = (uint32_t)avpriv_slicethread_create(&w->pool, w, ft_job, NULL, (int32_t)count);
    return true;
}
bool ff_ft_release(uint64_t graph)
{
    FilterWorkers *w = ft_graph(graph)->thread;
    avpriv_slicethread_free(&w->pool);
    return true;
}
bool ff_ft_free(uint64_t graph)
{
    av_freep(&ft_graph(graph)->thread);
    return true;
}
bool ff_ft_install(uint64_t graph, uint64_t count)
{
    FFFilterGraph *g = ft_graph(graph);
    g->p.nb_threads = (int32_t)count;
    g->thread_execute = ft_execute;
    return true;
}
bool ff_ft_has(uint64_t graph, uint64_t *present)
{
    *present = !!ft_graph(graph)->thread;
    return true;
}
bool ff_ft_assign(uint64_t job)
{
    const ViveFilterJob *j = (const ViveFilterJob *)(uintptr_t)job;
    FilterWorkers *w = fffiltergraph(j->ctx->graph)->thread;
    w->call = *j;
    return true;
}
bool ff_ft_execute(uint64_t job, uint64_t count)
{
    const ViveFilterJob *j = (const ViveFilterJob *)(uintptr_t)job;
    FilterWorkers *w = fffiltergraph(j->ctx->graph)->thread;
    avpriv_slicethread_execute(w->pool, (int32_t)count, 0);
    return true;
}

int ff_graph_thread_init(FFFilterGraph *graph)
{
    uint64_t rc;
    av_assert0(vive_filter_pool_create((uintptr_t)graph, (uint32_t)AVERROR(ENOMEM), &rc));
    return (int32_t)rc;
}
void ff_graph_thread_free(FFFilterGraph *graph) { av_assert0(vive_filter_pool_free((uintptr_t)graph)); }
