/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SNOW_COEFFICIENTS_H
#define VIVE_SNOW_COEFFICIENTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vsec_bit(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsec_full(uint64_t, uint64_t *);
bool vsec_inverse(uint64_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vsec_shape(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vsec_space(uint64_t, uint64_t *);
bool vsec_symbol(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsec_weight(uint64_t, uint64_t, uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_correlate_band(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_dequantize_band(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_encode_subband(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_quantize_band(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_visual_weights(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
