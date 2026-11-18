/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AMIX_SAMPLES_H
#define VIVE_AMIX_SAMPLES_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_amix_accumulate(const uint8_t *src, size_t src_bytes, uint8_t *dst, size_t dst_bytes,
                          uint64_t width, uint64_t big, uint64_t scale, uint64_t profile);
bool vive_amix_reset_scales(const uint8_t *weights, size_t weight_bytes, uint8_t *norms, size_t norm_bytes,
                            uint64_t sum_bits, uint64_t big);
bool vive_amix_scales(const uint8_t *state, size_t count, const uint8_t *weights, size_t weight_bytes,
                      uint8_t *norms, size_t norm_bytes, uint8_t *scales, size_t scale_bytes,
                      uint64_t sum_bits, uint64_t dropout_bits, uint64_t rate, uint64_t samples,
                      uint64_t normalize, uint64_t big);
bool vive_amix_precision(uint64_t dsp, uint8_t *src, size_t src_bytes, uint8_t *dst, size_t dst_bytes,
                         uint64_t width, uint64_t big, uint64_t probe_neon, uint64_t *profile);
bool vam_probe_mac(uint64_t dsp, const uint8_t *src, size_t src_bytes, uint8_t *dst, size_t dst_bytes,
                   uint64_t width, uint64_t gain);
#endif
