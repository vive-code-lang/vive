/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SVQ3_DECODER_H
#define VIVE_SVQ3_DECODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_svq3_block(const uint8_t *packet, size_t, uint8_t *state, size_t, uint8_t *coefficients, size_t,
                     uint64_t index, uint64_t type, uint64_t big, uint64_t *fault);
#endif
#endif
