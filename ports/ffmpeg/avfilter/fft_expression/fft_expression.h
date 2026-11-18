/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FFT_EXPRESSION_H
#define VIVE_FFMPEG_FFT_EXPRESSION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_spectral_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_spectral_destroy(uint64_t, uint64_t);
bool vive_spectral_evaluate(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_spectral_index(uint64_t, uint64_t, uint64_t *);
bool vive_spectral_overlap(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_spectral_prepare(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_spectral_setup(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_spectral_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_spectral_window(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vfe_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vfe_allocate(uint64_t, uint64_t, uint64_t *);
bool vfe_bins(uint64_t, uint64_t);
bool vfe_channel(uint64_t, uint64_t);
bool vfe_compile(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vfe_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vfe_copy(uint64_t, uint64_t, uint64_t);
bool vfe_downstream(uint64_t, uint64_t *);
bool vfe_evaluate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vfe_execute(uint64_t, uint64_t, uint64_t, uint64_t);
bool vfe_finish(uint64_t, uint64_t, uint64_t);
bool vfe_forward(uint64_t, uint64_t);
bool vfe_free_channel(uint64_t, uint64_t);
bool vfe_free_global(uint64_t);
bool vfe_inverse(uint64_t, uint64_t);
bool vfe_overlap(uint64_t, uint64_t);
bool vfe_plan(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vfe_prepare(uint64_t, uint64_t, uint64_t);
bool vfe_release(uint64_t);
bool vfe_request(uint64_t);
bool vfe_send(uint64_t, uint64_t, uint64_t *);
bool vfe_stop(uint64_t, uint64_t);
bool vfe_tables(uint64_t, uint64_t *);
bool vfe_wanted(uint64_t, uint64_t *);
bool vfe_window(uint64_t, uint64_t *);
#endif
