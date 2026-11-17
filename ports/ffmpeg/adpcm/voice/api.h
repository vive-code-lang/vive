/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ADPCM_VOICE_H
#define VIVE_FFMPEG_ADPCM_VOICE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_voice_packet(const uint8_t *src, size_t size,
                       uint64_t kind, uint64_t channels, uint64_t align, uint64_t initial,
                       uint64_t *samples, uint64_t *used);
bool vive_voice_ms_plane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                         uint64_t channels, uint64_t lane, uint64_t samples, uint64_t big,
                         uint64_t *out);
bool vive_voice_ct_plane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                         uint64_t channels, uint64_t lane, uint64_t big,
                         uint64_t history, uint64_t step, uint64_t *last, uint64_t *scale);
bool vive_voice_sb_stream(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                          uint64_t kind, uint64_t channels, uint64_t lane, uint64_t initial,
                          uint64_t big, uint64_t history, uint64_t step,
                          uint64_t *last, uint64_t *scale);
bool vive_voice_swf_plane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                          uint64_t channels, uint64_t lane, uint64_t samples, uint64_t big,
                          uint64_t *out);
bool vive_voice_zork_plane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                           uint64_t channels, uint64_t lane, uint64_t big,
                           uint64_t history, uint64_t index, uint64_t *last, uint64_t *final_index);
#endif
#endif
