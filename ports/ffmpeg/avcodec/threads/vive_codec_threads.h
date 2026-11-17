/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CODEC_THREADS_H
#define VIVE_FFMPEG_CODEC_THREADS_H
#include <stdbool.h>
#include <stdint.h>

bool ff_ct_configuration(uint64_t ctx, uint64_t *count, uint64_t *active, uint64_t *requested, uint64_t *low_delay, uint64_t *chunks);
bool ff_ct_capabilities(uint64_t ctx, uint64_t *frame, uint64_t *slice, uint64_t *automatic);
bool ff_ct_apply(uint64_t ctx, uint64_t count, uint64_t active);
bool ff_ct_warning(uint64_t ctx, uint64_t count, uint64_t maximum);
bool ff_ct_start(uint64_t ctx, uint64_t slice, uint64_t *status);
bool ff_ct_end(uint64_t ctx, uint64_t count, uint64_t frame);
bool ff_ct_offset(uint64_t offsets, uint64_t index, uint64_t *offset);
bool ff_ct_completed(uint64_t object, uint64_t at, uint64_t *n);
bool ff_ct_save(uint64_t object, uint64_t at, uint64_t count);
bool ff_ct_init(uint64_t object, uint64_t at, uint64_t cond, uint64_t *rc);
bool ff_ct_destroy(uint64_t object, uint64_t at, uint64_t cond);
bool ff_cs_action(uint64_t call, uint64_t offset, uint64_t *result);
bool ff_cs_indexed(uint64_t call, uint64_t index, uint64_t *result);
bool ff_cs_store(uint64_t address, uint64_t index, uint64_t value);
bool ff_cs_finish(void);
bool ff_sc_state(uint64_t ctx, uint64_t *count, uint64_t *height, uint64_t *active);
bool ff_sc_count(uint64_t ctx, uint64_t count);
bool ff_sc_inactive(uint64_t ctx);
bool ff_sc_cpus(uint64_t *count);
bool ff_sc_alloc(uint64_t ctx, uint64_t *allocated);
bool ff_sc_main_capable(uint64_t ctx, uint64_t *yes);
bool ff_sc_create(uint64_t ctx, uint64_t count, uint64_t main, uint64_t *result);
bool ff_sc_callbacks(uint64_t ctx);
bool ff_sc_free_pool(uint64_t ctx);
bool ff_sc_free(uint64_t ctx);
bool ff_sc_parameters(uint64_t call, uint64_t *ctx, uint64_t *jobs);
bool ff_sc_save_indexed(uint64_t call, uint64_t main);
bool ff_sc_default(uint64_t call, uint64_t *result);
bool ff_sc_save(uint64_t call);
bool ff_sc_main(uint64_t ctx, uint64_t *present);
bool ff_sc_execute(uint64_t ctx, uint64_t jobs, uint64_t main);
bool ff_sc_worker_parameters(uint64_t ctx, uint64_t *pool, uint64_t *first, uint64_t *size);
bool ff_sc_action(uint64_t ctx, uint64_t pool, uint64_t offset, uint64_t *result);
bool ff_sc_indexed(uint64_t ctx, uint64_t pool, uint64_t index, uint64_t lane, uint64_t *result);
bool ff_sc_result_buffer(uint64_t pool, uint64_t *address);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_codec_threads_start(uint64_t ctx, uint64_t maximum, uint64_t *status);
bool vive_codec_threads_release(uint64_t ctx);
bool vive_codec_threads_objects(uint64_t object, uint64_t offsets, uint64_t create, uint64_t *status);
bool vive_codec_serial_jobs(uint64_t call, uint64_t results, uint64_t count, uint64_t size, uint64_t indexed);
bool vive_codec_slice_free(uint64_t ctx);
bool vive_codec_slice_init(uint64_t ctx, uint64_t maximum, uint64_t oom, uint64_t *status);
bool vive_codec_slice_execute(uint64_t call, uint64_t mode, uint64_t *status);
bool vive_codec_slice_job(uint64_t ctx, uint64_t index, uint64_t lane);
#endif
#endif
