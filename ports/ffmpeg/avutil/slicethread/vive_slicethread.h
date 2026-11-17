/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VIVE_SLICETHREAD_H
#define VIVE_FFMPEG_VIVE_SLICETHREAD_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vs_job_counts(uint64_t ctx, uint64_t *jobs, uint64_t *active);
bool ff_vs_ticket(uint64_t ctx, uint64_t first, uint64_t *n);
bool ff_vs_job(uint64_t ctx, uint64_t index, uint64_t lane, uint64_t jobs, uint64_t active);
bool ff_vs_main(uint64_t ctx);
bool ff_vs_pool(uint64_t ctx, uint64_t *threads, uint64_t *main);
bool ff_vs_jobs(uint64_t ctx, uint64_t jobs, uint64_t active);
bool ff_vs_reset_ticket(uint64_t ctx, uint64_t first, uint64_t value);
bool ff_vs_at(uint64_t ctx, uint64_t index, uint64_t *worker);
bool ff_vs_gate(uint64_t worker, uint64_t *ctx, uint64_t *mutex, uint64_t *cond, uint64_t *ready);
bool ff_vs_completion(uint64_t ctx, uint64_t *mutex, uint64_t *cond, uint64_t *ready);
bool ff_vs_flag(uint64_t address, uint64_t *value);
bool ff_vs_set_flag(uint64_t address, uint64_t value);
bool ff_vs_stopping(uint64_t ctx, uint64_t *yes);
bool ff_vs_stop(uint64_t ctx);
bool ff_vs_lock(uint64_t mutex);
bool ff_vs_unlock(uint64_t mutex);
bool ff_vs_wait(uint64_t cond, uint64_t mutex);
bool ff_vs_signal(uint64_t cond);
bool ff_vs_context(uint64_t slot, uint64_t *ctx);
bool ff_vs_destroy(uint64_t object, uint64_t condition);
bool ff_vs_join(uint64_t worker);
bool ff_vs_free_workers(uint64_t ctx);
bool ff_vs_free(uint64_t slot);
bool ff_vs_cpus(uint64_t *n);
bool ff_vs_new(uint64_t slot, uint64_t *ctx);
bool ff_vs_workers(uint64_t ctx, uint64_t count, uint64_t *ok);
bool ff_vs_install(uint64_t ctx, uint64_t call, uint64_t count);
bool ff_vs_init_ticket(uint64_t ctx, uint64_t first);
bool ff_vs_init(uint64_t object, uint64_t condition, uint64_t *rc);
bool ff_vs_set_threads(uint64_t ctx, uint64_t threads);
bool ff_vs_bind(uint64_t worker, uint64_t ctx);
bool ff_vs_launch(uint64_t worker, uint64_t *rc);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avslice_worker(uint64_t worker);
bool vive_avslice_execute(uint64_t ctx, uint64_t jobs, uint64_t execute_main);
bool vive_avslice_free(uint64_t slot);
bool vive_avslice_create(uint64_t slot, uint64_t call, uint64_t n, uint64_t main, uint64_t max_auto, uint64_t oom, uint64_t *status);
#endif
#endif
