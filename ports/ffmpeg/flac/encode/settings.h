/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FLAC_ENCODE_SETTINGS_H
#define VIVE_FFMPEG_FLAC_ENCODE_SETTINGS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_flac_enc_depth(uint64_t sample_bytes, uint64_t requested, uint64_t experimental,
                         uint64_t *bits, uint64_t *code, uint64_t *warning);
bool vive_flac_enc_layout(const uint8_t *ids, size_t size, uint64_t channels,
                          uint64_t unspecified, uint64_t *message);
bool vive_flac_enc_rate(uint64_t rate, uint64_t *code, uint64_t *extra);
bool vive_flac_enc_profile(uint64_t requested, uint64_t kind, uint64_t low, uint64_t high,
                           uint64_t method, uint64_t part_low, uint64_t part_high,
                           uint64_t *level, uint64_t *milliseconds, uint64_t *predictor,
                           uint64_t *first, uint64_t *last, uint64_t *search,
                           uint64_t *pmin, uint64_t *pmax, uint64_t *diagnostic);
bool vive_flac_enc_block(uint64_t rate, uint64_t milliseconds, uint64_t requested,
                         uint64_t *block);
bool vive_flac_enc_frame_limit(uint64_t block, uint64_t channels, uint64_t bits, uint64_t *size);
bool vive_flac_enc_streaminfo(uint8_t *dst, size_t size, const uint8_t *digest, size_t digest_size,
                              uint64_t block, uint64_t min_frame, uint64_t max_frame, uint64_t rate,
                              uint64_t channels, uint64_t bits, uint64_t samples);
#endif
