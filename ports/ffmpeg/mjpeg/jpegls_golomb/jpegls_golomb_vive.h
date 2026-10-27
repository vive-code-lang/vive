/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JPEGLS_GOLOMB_H
#define VIVE_JPEGLS_GOLOMB_H
#include <stdbool.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jls_golomb_k(uint64_t count, uint64_t sum, uint64_t run_type, uint64_t *k);
bool vive_jls_regular_decode(uint64_t raw, uint64_t count, uint64_t bias, uint64_t near,
                             uint64_t k, uint64_t *error);
bool vive_jls_regular_encode(uint64_t residual, uint64_t range, uint64_t count, uint64_t bias,
                             uint64_t near, uint64_t k, uint64_t *error, uint64_t *code);
#endif
#endif

