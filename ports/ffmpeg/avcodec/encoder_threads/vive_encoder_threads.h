/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ENCODER_THREADS_H
#define VIVE_FFMPEG_ENCODER_THREADS_H
#include <stdint.h>
#include <stdbool.h>

bool ff_eq_pool(uint64_t ctx, uint64_t *state);
bool ff_eq_locks(uint64_t state, uint64_t *mutex, uint64_t *ready, uint64_t *finished, uint64_t *complete);
bool ff_eq_lock(uint64_t mutex);
bool ff_eq_unlock(uint64_t mutex);
bool ff_eq_wait(uint64_t cond, uint64_t mutex);
bool ff_eq_signal(uint64_t cond);
bool ff_eq_broadcast(uint64_t cond);
bool ff_eq_exiting(uint64_t state, uint64_t *yes);
bool ff_eq_size(uint64_t state, uint64_t *n);
bool ff_eq_write(uint64_t state, uint64_t *index);
bool ff_eq_read(uint64_t state, uint64_t *index);
bool ff_eq_result(uint64_t state, uint64_t *index);
bool ff_eq_claim(uint64_t state, uint64_t index);
bool ff_eq_submit(uint64_t state, uint64_t index);
bool ff_eq_retire(uint64_t state, uint64_t index);
bool ff_eq_task(uint64_t state, uint64_t i, uint64_t *job);
bool ff_eq_encode(uint64_t ctx, uint64_t job, uint64_t *rc);
bool ff_eq_publish(uint64_t job, uint64_t rc);
bool ff_eq_close_ctx(uint64_t ctx);
bool ff_eq_move_frame(uint64_t job, uint64_t frame);
bool ff_eq_done(uint64_t job, uint64_t *yes);
bool ff_eq_clear(uint64_t job);
bool ff_eq_take(uint64_t packet, uint64_t job);
bool ff_eq_got(uint64_t addr, uint64_t job);
bool ff_eq_return(uint64_t job, uint64_t *rc);
bool ff_eq_threads(uint64_t ctx, uint64_t *n);
bool ff_en_requested(uint64_t ctx, uint64_t *yes);
bool ff_en_capable(uint64_t ctx, uint64_t *yes);
bool ff_en_settings(uint64_t ctx, uint64_t *count, uint64_t *mjpeg, uint64_t *huffyuv, uint64_t *fixed, uint64_t *pass1);
bool ff_en_set_count(uint64_t ctx, uint64_t n);
bool ff_en_cpus(uint64_t *n);
bool ff_en_option(uint64_t ctx, uint64_t nondeterministic, uint64_t *rc, uint64_t *value);
bool ff_en_warn(uint64_t ctx, uint64_t reason);
bool ff_en_alloc(uint64_t ctx, uint64_t *state);
bool ff_en_init_group(uint64_t state, uint64_t *rc);
bool ff_en_destroy_group(uint64_t state);
bool ff_en_init_exit(uint64_t state);
bool ff_en_stop(uint64_t state);
bool ff_en_size(uint64_t state, uint64_t n);
bool ff_en_input(uint64_t job, uint64_t *ok);
bool ff_en_packet(uint64_t job, uint64_t *ok);
bool ff_en_free_input(uint64_t job);
bool ff_en_free_packet(uint64_t job);
bool ff_en_pending(uint64_t state, uint64_t *n);
bool ff_en_join(uint64_t state);
bool ff_en_release(uint64_t ctx);
bool ff_en_parameters(uint64_t *par);
bool ff_en_free_parameters(uint64_t par);
bool ff_en_from(uint64_t par, uint64_t ctx, uint64_t *rc);
bool ff_en_to(uint64_t child, uint64_t par, uint64_t *rc);
bool ff_en_new_ctx(uint64_t ctx, uint64_t *child);
bool ff_en_copy_options(uint64_t dst, uint64_t src, uint64_t specific, uint64_t *rc);
bool ff_en_private(uint64_t ctx, uint64_t *has);
bool ff_en_disable(uint64_t child);
bool ff_en_has_matrix(uint64_t ctx, uint64_t kind, uint64_t *has);
bool ff_en_matrix(uint64_t dst, uint64_t src, uint64_t kind, uint64_t *ok);
bool ff_en_callbacks(uint64_t dst, uint64_t src);
bool ff_en_open(uint64_t child, uint64_t parent, uint64_t *rc);
bool ff_en_bind(uint64_t child, uint64_t state);
bool ff_en_launch(uint64_t state, uint64_t i, uint64_t child, uint64_t *rc);
bool ff_en_active(uint64_t ctx);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_encoder_worker(uint64_t ctx);
bool vive_encoder_submit(uint64_t ctx, uint64_t packet, uint64_t frame, uint64_t got, uint64_t *status);
bool vive_encoder_pool_free(uint64_t ctx);
bool vive_encoder_pool_init(uint64_t ctx, uint64_t maximum, uint64_t oom, uint64_t invalid, uint64_t *status);
#endif
#endif
