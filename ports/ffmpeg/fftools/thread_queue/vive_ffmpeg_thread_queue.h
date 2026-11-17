/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_THREAD_QUEUE_H
#define VIVE_FFMPEG_THREAD_QUEUE_H
#include <stdbool.h>
#include <stdint.h>
bool fftq_alloc(uint64_t *);
bool fftq_choke(uint64_t, uint64_t);
bool fftq_choked(uint64_t, uint64_t *);
bool fftq_cond(uint64_t, uint64_t *);
bool fftq_cond_free(uint64_t);
bool fftq_count(uint64_t, uint64_t *);
bool fftq_discard(uint64_t, uint64_t);
bool fftq_flags(uint64_t, uint64_t, uint64_t *);
bool fftq_free(uint64_t);
bool fftq_index_read(uint64_t, uint64_t *);
bool fftq_index_write(uint64_t, uint64_t, uint64_t *);
bool fftq_indices_alloc(uint64_t, uint64_t, uint64_t *);
bool fftq_indices_free(uint64_t);
bool fftq_lock(uint64_t);
bool fftq_mark(uint64_t, uint64_t, uint64_t);
bool fftq_mutex(uint64_t, uint64_t *);
bool fftq_mutex_free(uint64_t);
bool fftq_readable(uint64_t, uint64_t *);
bool fftq_streams_alloc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool fftq_streams_free(uint64_t);
bool fftq_unlock(uint64_t);
bool fftq_value_read(uint64_t, uint64_t, uint64_t *);
bool fftq_value_write(uint64_t, uint64_t, uint64_t *);
bool fftq_values_alloc(uint64_t, uint64_t, uint64_t *);
bool fftq_values_free(uint64_t);
bool fftq_wait(uint64_t);
bool fftq_wake(uint64_t);
bool fftq_writable(uint64_t, uint64_t *);
bool vive_ffmpeg_tq_alloc(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_ffmpeg_tq_choke(uint64_t x0, uint64_t x1);
bool vive_ffmpeg_tq_finish(uint64_t x0, uint64_t x1, uint64_t x2);
bool vive_ffmpeg_tq_free(uint64_t x0);
bool vive_ffmpeg_tq_receive(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result0, uint64_t *result1);
bool vive_ffmpeg_tq_send(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
#endif
