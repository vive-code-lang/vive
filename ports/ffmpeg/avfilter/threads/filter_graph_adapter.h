/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_FILTER_GRAPH_LOCAL
#include VIVE_FILTER_GRAPH_LOCAL
#else
#include <vive_filter_threads.h>
#endif
#include "libavutil/avassert.h"

static FFFilterGraph *fg_graph(uint64_t h) { return (FFFilterGraph *)(uintptr_t)h; }

bool ff_fg_state(uint64_t graph, uint64_t *enabled, uint64_t *installed, uint64_t *supplied)
{
    FFFilterGraph *g = fg_graph(graph);
    *enabled = !!g->p.thread_type;
    *installed = !!g->thread_execute;
    *supplied = !!g->p.execute;
    return true;
}
bool ff_fg_use(uint64_t graph)
{
    fg_graph(graph)->thread_execute = fg_graph(graph)->p.execute;
    return true;
}
bool ff_fg_init(uint64_t graph, uint64_t *rc)
{
    *rc = (uint32_t)ff_graph_thread_init(fg_graph(graph));
    return true;
}
bool ff_fg_log(uint64_t graph, uint64_t rc)
{
    av_log(&fg_graph(graph)->p, AV_LOG_ERROR, "Error initializing threading: %s.\n", av_err2str((int32_t)rc));
    return true;
}
bool ff_fg_disable(uint64_t graph, uint64_t set_count)
{
    FFFilterGraph *g = fg_graph(graph);
    g->p.thread_type = 0;
    if (set_count) g->p.nb_threads = 1;
    return true;
}

static int fg_prepare(FFFilterGraph *g)
{
    uint64_t rc;
    av_assert0(vive_filter_graph_prepare((uintptr_t)g, &rc));
    return (int32_t)rc;
}
