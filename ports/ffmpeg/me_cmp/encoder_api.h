/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ME_ENCODER_API_H
#define VIVE_FFMPEG_ME_ENCODER_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vmec_add(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vmec_diff(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vmec_escape(uint64_t, uint64_t *);
bool vmec_fdct(uint8_t *, size_t, uint64_t);
bool vmec_idct(uint8_t *, size_t);
bool vmec_inter_mode(uint64_t);
bool vmec_packed_diff(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vmec_qscale(uint64_t, uint64_t *);
bool vmec_quantize(uint8_t *, size_t, uint64_t, uint64_t *);
bool vmec_rate(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vmec_sse(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vmec_sum(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vmec_unquantize(uint8_t *, size_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_me_coefficient_bits(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_me_encoder_score(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#if CONFIG_GPL
bool vive_me_encoder_dct264(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
#endif
