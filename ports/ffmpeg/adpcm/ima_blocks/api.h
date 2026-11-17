/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ADPCM_IMA_BLOCKS_API_H
#define VIVE_FFMPEG_ADPCM_IMA_BLOCKS_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ima_block_packet(const uint8_t *src, size_t size, uint64_t kind,
                           uint64_t bits, uint64_t channels, uint64_t align,
                           uint64_t *count, uint64_t *published, uint64_t *used);
bool vive_ima_wav_lane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                       uint64_t xbox, uint64_t bits, uint64_t channels, uint64_t lane,
                       uint64_t big, uint64_t samples, uint64_t *last, uint64_t *next);
bool vive_ima_dk3_block(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                        uint64_t big, uint64_t words);
bool vive_ima_block_lane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                         uint64_t kind, uint64_t channels, uint64_t lane, uint64_t big,
                         uint64_t samples, uint64_t history, uint64_t index,
                         uint64_t *last, uint64_t *next);
#endif
#endif
