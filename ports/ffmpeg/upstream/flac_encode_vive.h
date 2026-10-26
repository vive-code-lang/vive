/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_FLAC_ENCODE_H
#define VIVE_FFMPEG_FLAC_ENCODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_flac_encode_frame(const uint8_t *pcm, size_t pcm_size, uint8_t *frame, size_t capacity,
                            uint64_t channels, uint64_t sample_rate, uint64_t samples,
                            uint64_t frame_number, uint64_t *pcm_bytes, uint64_t *frame_bytes);
#endif
