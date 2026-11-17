/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VIVE_EXECUTOR_H
#define VIVE_FFMPEG_VIVE_EXECUTOR_H
#include <stdbool.h>
#include <stdint.h>

bool ff_ex_head(uint64_t executor, uint64_t *link);
bool ff_ex_read(uint64_t link, uint64_t *task);
bool ff_ex_next(uint64_t task, uint64_t *link);
bool ff_ex_write(uint64_t link, uint64_t task);
bool ff_ex_higher(uint64_t executor, uint64_t a, uint64_t b, uint64_t *yes);
bool ff_ex_ready(uint64_t executor, uint64_t task, uint64_t *yes);
bool ff_ex_run(uint64_t executor, uint64_t task, uint64_t local);
bool ff_ex_count(uint64_t executor, uint64_t *n);
bool ff_ex_lock(uint64_t executor);
bool ff_ex_unlock(uint64_t executor);
bool ff_ex_wait(uint64_t executor);
bool ff_ex_signal(uint64_t executor);
bool ff_ex_broadcast(uint64_t executor);
bool ff_ex_dying(uint64_t executor, uint64_t *yes);
bool ff_ex_stop(uint64_t executor);
bool ff_ex_reader(uint64_t worker, uint64_t *executor, uint64_t *local);
bool ff_ex_recursive(uint64_t executor, uint64_t *nested);
bool ff_ex_reenter(uint64_t executor, uint64_t nested);
bool ff_ex_locals(uint64_t executor, uint64_t *local);
bool ff_ex_ranked(uint64_t executor, uint64_t *mode);
bool ff_ex_bucket_take(uint64_t executor, uint64_t *task);
bool ff_ex_bucket_push(uint64_t executor, uint64_t task);
bool ff_ex_join(uint64_t executor, uint64_t i);
bool ff_ex_destroy(uint64_t executor, uint64_t cond);
bool ff_ex_free_storage(uint64_t executor, uint64_t field);
bool ff_ex_load(uint64_t slot, uint64_t *executor);
bool ff_ex_clear(uint64_t slot);
bool ff_ex_callbacks(uint64_t table, uint64_t ranked, uint64_t *user, uint64_t *ready, uint64_t *run, uint64_t *higher);
bool ff_ex_alloc(uint64_t table, uint64_t ranked, uint64_t *executor);
bool ff_ex_storage(uint64_t executor, uint64_t count, uint64_t local, uint64_t *ok);
bool ff_ex_new_buckets(uint64_t executor, uint64_t *ok);
bool ff_ex_init(uint64_t executor, uint64_t cond, uint64_t *ok);
bool ff_ex_start(uint64_t executor, uint64_t i, uint64_t *ok);
bool ff_ex_set_count(uint64_t executor, uint64_t n);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avexec_worker(uint64_t worker);
bool vive_avexec_execute(uint64_t executor, uint64_t task, uint64_t native_threads);
bool vive_avexec_free(uint64_t slot);
bool vive_avexec_alloc(uint64_t table, uint64_t count, uint64_t mode, uint64_t *result);
#endif
#endif
