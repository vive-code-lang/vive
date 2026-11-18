/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AFFTDN_SPECTRUM_H
#define VIVE_AFFTDN_SPECTRUM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define VAS_IN(name) const uint8_t *name, size_t name##_size
#define VAS_OUT(name) uint8_t *name, size_t name##_size

bool vive_afftdn_estimate(VAS_IN(fft), VAS_IN(variance), VAS_OUT(prior), VAS_OUT(clean),
                          VAS_OUT(noisy), VAS_OUT(gain), uint64_t wide, uint64_t ratio_bits,
                          uint64_t started, uint64_t big);
bool vive_afftdn_track(VAS_IN(noisy), uint64_t floor_bits, uint64_t offset_bits,
                       uint64_t old_bits, uint64_t big, uint64_t *update, uint64_t *noise_floor);
bool vive_afftdn_mask(VAS_IN(clean), VAS_IN(index), VAS_IN(alpha), VAS_IN(beta),
                      VAS_IN(spread), VAS_IN(variance), VAS_IN(minimum), VAS_OUT(bands),
                      VAS_OUT(memory), VAS_OUT(band_amount), VAS_OUT(amount), VAS_OUT(gain),
                      uint64_t maximum_bits, uint64_t big);
bool vive_afftdn_smooth(VAS_IN(gain), VAS_OUT(smoothed), uint64_t radius, uint64_t big);
bool vive_afftdn_apply_gain(VAS_IN(gain), VAS_OUT(fft), uint64_t wide, uint64_t big);
bool vive_afftdn_synthesis(VAS_IN(fft), VAS_IN(window), VAS_OUT(output), uint64_t wide,
                           uint64_t big);

#undef VAS_IN
#undef VAS_OUT
#endif
