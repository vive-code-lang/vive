/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ADAPTIVE_SAMPLES_H
#define VIVE_ADAPTIVE_SAMPLES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_adaptive_row(const uint8_t *input, size_t input_bytes,
                       const uint8_t *desired, size_t desired_bytes,
                       uint8_t *out, size_t output_bytes, uint8_t *delay, size_t delay_bytes,
                       uint8_t *coeffs, size_t coeff_bytes, uint8_t *tmp, size_t tmp_bytes,
                       uint64_t order, uint64_t offset, uint64_t mu_bits, uint64_t eps_bits,
                       uint64_t leakage_bits, uint64_t mode, uint64_t fourth, uint64_t disabled,
                       uint64_t width, uint64_t big, uint64_t dot_profile, uint64_t mul_profile,
                       uint64_t mac_profile, uint64_t *next_offset);

bool vive_adaptive_mac_precision(uint64_t dsp, uint8_t *src, size_t src_bytes, uint8_t *dst,
                                 size_t dst_bytes, uint64_t width, uint64_t big, uint64_t probe_neon, uint64_t *profile);
bool vive_adaptive_mul_precision(uint64_t dsp, uint8_t *data, size_t bytes, uint64_t width,
                                 uint64_t big, uint64_t *profile);
bool vad_probe_mac(uint64_t dsp, const uint8_t *src, size_t src_bytes, uint8_t *dst,
                   size_t dst_bytes, uint64_t width, uint64_t gain);
bool vad_probe_scale(uint64_t dsp, uint8_t *data, size_t bytes, uint64_t width, uint64_t gain);
#endif
