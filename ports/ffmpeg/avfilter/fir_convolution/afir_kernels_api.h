/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AFIR_KERNELS_API_H
#define VIVE_AFIR_KERNELS_API_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool vive_afir_add_f32(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_afir_add_f64(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_afir_blend_f32(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_afir_blend_f64(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_afir_channels(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_afir_copy(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_afir_gain_f32(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_afir_gain_f64(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_afir_input_f32(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_afir_input_f64(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_afir_multiply_f32(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_afir_multiply_f64(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_afir_output_f32(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_afir_output_f64(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_afir_partition(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_afir_scale_f32(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_afir_scale_f64(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_afir_shift(uint8_t *, size_t, uint64_t);
bool vive_afir_zero(uint8_t *, size_t);

bool afk_add(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool afk_blend(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool afk_copy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool afk_geometry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool afk_input(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool afk_lane_alignment(uint64_t, uint64_t *);
bool afk_loading(uint64_t, uint64_t, uint64_t *);
bool afk_multiply(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool afk_output(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool afk_report_coeff(uint64_t, uint64_t, uint64_t);
bool afk_save_loading(uint64_t, uint64_t, uint64_t);
bool afk_save_segment(uint64_t, uint64_t, uint64_t, uint64_t);
bool afk_segment(uint64_t, uint64_t, uint64_t, uint64_t *);
bool afk_segments(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool afk_shift(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool afk_transform(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool afk_zero(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
