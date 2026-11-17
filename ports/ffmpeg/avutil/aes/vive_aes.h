/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_AES_H
#define VIVE_AVUTIL_AES_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_av_aes_schedule(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
#define AV_AES_BLOCKS(name) bool name(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, \
                                      const uint8_t *, size_t, const uint8_t *, size_t, \
                                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
                                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
AV_AES_BLOCKS(vive_av_aes_blocks);
AV_AES_BLOCKS(vive_av_aes_aliased);
#undef AV_AES_BLOCKS
#endif
#endif
