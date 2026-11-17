/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_FLAC_ENCODE_H
#define VIVE_FFMPEG_FLAC_ENCODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "frame_bridge.h"

bool vive_flac_enc_unpack(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_flac_enc_stereo(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_flac_enc_wasted(uint8_t *, size_t, const uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t *);

bool vive_flac_subframe_model(uint8_t *samples, size_t, const uint8_t *wide, size_t,
                               uint8_t *residual, size_t, uint8_t *params, size_t, uint8_t *coefs, size_t,
                               uint8_t *sums, size_t, uint8_t *scratch, size_t, uint64_t n, uint64_t obits,
                               uint64_t wasted, uint64_t verbatim, uint64_t lpc_type, uint64_t passes,
                               uint64_t precision, uint64_t min_order, uint64_t max_order, uint64_t method,
                               uint64_t pmin, uint64_t pmax, uint64_t exact, uint64_t multi, uint64_t mode,
                               uint64_t big, uint64_t arithmetic, uint64_t *type_code, uint64_t *order,
                               uint64_t *shift, uint64_t *porder, uint64_t *bits);
bool vive_flac_write_subframe(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, const uint8_t *, size_t, uint64_t start,
                              uint64_t count, uint64_t type, uint64_t obits, uint64_t wasted,
                              uint64_t precision, uint64_t shift, uint64_t mode, uint64_t porder,
                              uint64_t big, uint64_t *end);
#endif
