/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_FLAC_ENCODE_H
#define VIVE_FFMPEG_FLAC_ENCODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_flac_encode_frame(const uint8_t *pcm, size_t pcm_size, uint8_t *frame, size_t capacity,
                            uint64_t channels, uint64_t sample_rate, uint64_t samples,
                            uint64_t frame_number, uint64_t *pcm_bytes, uint64_t *frame_bytes);
bool vive_flac_encode_frame_bits(const uint8_t *, size_t, uint8_t *, size_t,
                                 uint64_t channels, uint64_t rate, uint64_t bits, uint64_t samples,
                                 uint64_t number, uint64_t *pcm_bytes, uint64_t *frame_bytes);
bool vive_flac_encode_frame_mode(const uint8_t *, size_t, uint8_t *, size_t,
                                 uint64_t channels, uint64_t rate, uint64_t bits, uint64_t samples,
                                 uint64_t number, uint64_t mode, uint64_t *pcm_bytes, uint64_t *frame_bytes);
typedef bool ViveFlacPcmMap(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
ViveFlacPcmMap vive_flac_pack24_le, vive_flac_pack24_be, vive_flac_pack16_be, vive_flac_pack32_be;
#endif
