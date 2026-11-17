/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ADPCM_ENCODER_API_H
#define VIVE_ADPCM_ENCODER_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_enc_layout(uint64_t mode, uint64_t channels, uint64_t block,
                     uint64_t trellis, uint64_t *reason, uint64_t *frames,
                     uint64_t *align, uint64_t *extra);
bool vive_enc_ms_extradata(uint8_t *dst, size_t bytes, uint64_t frames);
bool vive_enc_packet_span(uint64_t mode, uint64_t channels, uint64_t frames,
                          uint64_t align, uint64_t *bytes);
bool vive_enc_write_lane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                         uint8_t *codes, size_t code_bytes,
                         uint8_t *paths, size_t path_bytes,
                         uint8_t *nodes, size_t node_bytes,
                         uint8_t *hash, size_t hash_bytes,
                         uint64_t mode, uint64_t lane, uint64_t channels,
                         uint64_t frames, uint64_t big, uint64_t stride,
                         uint64_t frontier, uint64_t first, uint64_t second,
                         uint64_t step, uint64_t *last, uint64_t *previous,
                         uint64_t *next_step);
#endif
#endif
