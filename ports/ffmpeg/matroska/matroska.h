/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MATROSKA_H
#define VIVE_MATROSKA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_open(const uint8_t *src, size_t bytes, uint64_t *segment_end,
                   uint64_t *tracks_start, uint64_t *tracks_end, uint64_t *scale_ns,
                   uint64_t *media_start, uint64_t *duration_width, uint64_t *duration_bits);
bool vive_mkv_select(const uint8_t *src, size_t bytes, uint64_t tracks_start, uint64_t tracks_end,
                     uint64_t *video, uint64_t *audio);
bool vive_mkv_track(const uint8_t *src, size_t bytes, uint64_t cursor, uint64_t tracks_end,
                    uint64_t *next, uint64_t *number, uint64_t *kind, uint64_t *first,
                    uint64_t *second, uint64_t *private_at, uint64_t *private_len, uint64_t *default_ns);
bool vive_mkv_packet(const uint8_t *src, size_t bytes, uint64_t segment_end, uint64_t cursor,
                     uint64_t cluster_end, uint64_t cluster_time, uint64_t video, uint64_t audio,
                     uint64_t tracks_start, uint64_t tracks_end, uint64_t *next, uint64_t *bound,
                     uint64_t *base, uint64_t *track, uint64_t *pts, uint64_t *key, uint64_t *block_at,
                     uint64_t *payload_at, uint64_t *payload_len, uint64_t *block_duration);
#endif
