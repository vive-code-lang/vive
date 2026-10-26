/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_FLAC_H
#define VIVE_FFMPEG_FLAC_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_flac_frame(const uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t channels, uint64_t rate, uint64_t bits,
                     uint64_t max_block, uint64_t *pcm_bytes, uint64_t *consumed_bytes);

#endif
