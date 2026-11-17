/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_RECURSIVE_LS_H
#define VIVE_FFMPEG_RECURSIVE_LS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_arls_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_arls_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_arls_slice(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_arls_activate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_arls_close(uint64_t);
bool vrl_set_shape(uint64_t, uint64_t, uint64_t);
bool vrl_ensure_bank(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vrl_plane_count(uint64_t, uint64_t *);
bool vrl_initialize_plane(uint64_t, uint64_t, uint64_t);
bool vrl_release_bank(uint64_t, uint64_t);

bool vive_arls_diagonal(uint8_t *p, size_t bytes, uint64_t kernel, uint64_t delta,
                        uint64_t width, uint64_t big);
bool vive_arls_row(const uint8_t *input, size_t input_bytes, const uint8_t *desired, size_t desired_bytes,
                   uint8_t *output, size_t out_bytes, uint8_t *delay, size_t delay_bytes,
                   uint8_t *coeffs, size_t coeff_bytes, uint8_t *gains, size_t gain_bytes,
                   uint8_t *u, size_t u_bytes, uint8_t *tmp, size_t tmp_bytes,
                   uint8_t *p, size_t p_bytes, uint8_t *dp, size_t dp_bytes,
                   uint64_t order, uint64_t offset, uint64_t lambda, uint64_t mode,
                   uint64_t disabled, uint64_t width, uint64_t big, uint64_t dot_profile, uint64_t *next);
#endif
