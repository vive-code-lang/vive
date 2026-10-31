/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_PREDICTOR_EXPORTS_H
#define VIVE_WV_PREDICTOR_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_wv_predict(uint8_t *state, size_t state_bytes, uint64_t terms, uint64_t pos,
                     uint64_t stereo, uint64_t narrow, uint64_t joint, uint64_t left,
                     uint64_t right, uint64_t checksum, uint64_t *l, uint64_t *r,
                     uint64_t *crc, uint64_t *valid);
#endif
#endif
