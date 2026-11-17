/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AFFINE_PROJECTION_H
#define VIVE_FFMPEG_AFFINE_PROJECTION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aap_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aap_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aap_slice(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aap_activate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aap_close(uint64_t);
bool vap_shape(uint64_t, uint64_t, uint64_t);
bool vap_ensure_bank(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vap_channels(uint64_t, uint64_t *);
bool vap_initialize_rows(uint64_t, uint64_t);
bool vap_release_bank(uint64_t, uint64_t);
bool vive_aap_init_rows(uint8_t *, size_t, uint64_t, uint64_t);

bool vive_aap_row(const uint8_t *input, size_t input_bytes, const uint8_t *desired, size_t desired_bytes,
                  uint8_t *output, size_t output_bytes, uint8_t *delay, size_t delay_bytes,
                  uint8_t *coeffs, size_t coeff_bytes, uint8_t *tmp, size_t tmp_bytes,
                  uint8_t *errors, size_t errors_bytes, uint8_t *perm, size_t perm_bytes,
                  uint8_t *history, size_t history_bytes, uint8_t *weights, size_t weights_bytes,
                  uint8_t *updates, size_t updates_bytes, uint8_t *matrix, size_t matrix_bytes,
                  uint8_t *inverse, size_t inverse_bytes, uint8_t *rows, size_t rows_bytes,
                  uint8_t *offsets, size_t offsets_bytes, uint64_t order, uint64_t projection,
                  uint64_t mu, uint64_t delta, uint64_t mode, uint64_t disabled,
                  uint64_t profile, uint64_t width, uint64_t big);
#endif
