/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FILTER_THREADS_H
#define VIVE_FFMPEG_FILTER_THREADS_H
#include <stdint.h>
#include <stdbool.h>

bool ff_fj_invoke(uint64_t job, uint64_t index, uint64_t count, uint64_t *result);
bool ff_fj_results(uint64_t job, uint64_t *ptr);
bool ff_fj_store(uint64_t ptr, uint64_t index, uint64_t value);
bool ff_fj_capable(uint64_t ctx, uint64_t *yes);
bool ff_fj_permitted(uint64_t ctx, uint64_t *yes);
bool ff_fj_executor(uint64_t ctx, uint64_t *yes);
bool ff_fj_bind(uint64_t ctx, uint64_t enabled);
bool ff_fg_state(uint64_t graph, uint64_t *enabled, uint64_t *installed, uint64_t *supplied);
bool ff_fg_use(uint64_t graph);
bool ff_fg_init(uint64_t graph, uint64_t *rc);
bool ff_fg_log(uint64_t graph, uint64_t rc);
bool ff_fg_disable(uint64_t graph, uint64_t set_count);
bool ff_ft_threads(uint64_t graph, uint64_t *count);
bool ff_ft_allocate(uint64_t graph, uint64_t *present);
bool ff_ft_create(uint64_t graph, uint64_t count, uint64_t *actual);
bool ff_ft_release(uint64_t graph);
bool ff_ft_free(uint64_t graph);
bool ff_ft_install(uint64_t graph, uint64_t count);
bool ff_ft_has(uint64_t graph, uint64_t *present);
bool ff_ft_assign(uint64_t job);
bool ff_ft_execute(uint64_t job, uint64_t count);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_filter_job_run(uint64_t job, uint64_t index, uint64_t count);
bool vive_filter_jobs_serial(uint64_t job, uint64_t count);
bool vive_filter_bind_workers(uint64_t ctx);
bool vive_filter_worker_count(uint64_t requested, uint64_t graph, uint64_t *n);
bool vive_filter_graph_prepare(uint64_t graph, uint64_t *status);
bool vive_filter_graph_offline(uint64_t graph);
bool vive_filter_pool_create(uint64_t graph, uint64_t oom, uint64_t *status);
bool vive_filter_pool_free(uint64_t graph);
bool vive_filter_pool_dispatch(uint64_t job, uint64_t count);
#endif
#endif
