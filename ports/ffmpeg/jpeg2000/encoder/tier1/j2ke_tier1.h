/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_J2KE_TIER1_H
#define VIVE_FFMPEG_J2KE_TIER1_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_j2ke_mq_bit(uint64_t coder, uint64_t context, uint64_t bit);
bool ff_vive_j2ke_flush_pass(uint64_t coder, uint8_t *passes, size_t bytes, uint64_t index,
                             uint64_t *total, uint64_t *tail);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2ke_codeblock(uint64_t coder, uint8_t *data, size_t data_bytes,
                         uint8_t *flags, size_t flags_bytes, uint8_t *passes, size_t passes_bytes,
                         const uint8_t *sig, size_t sig_bytes, const uint8_t *sign, size_t sign_bytes,
                         const uint8_t *xorbits, size_t xor_bytes, uint64_t width, uint64_t height,
                         uint64_t stride, uint64_t band, uint64_t pass_size, uint64_t dist_offset,
                         uint64_t big, uint64_t *planes, uint64_t *count);
#endif
#endif
