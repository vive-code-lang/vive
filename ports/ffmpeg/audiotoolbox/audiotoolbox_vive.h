/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AUDIOTOOLBOX_H
#define VIVE_FFMPEG_AUDIOTOOLBOX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_at_format(uint64_t codec, uint64_t *format);
bool vive_at_stream(uint64_t format, uint64_t extra, uint64_t raw, uint64_t align,
                    uint64_t packet, uint64_t rate, uint64_t channels,
                    uint64_t *bits, uint64_t *bytes, uint64_t *fixed, uint64_t *header,
                    uint64_t *fallback_rate, uint64_t *fallback_channels);
bool vive_at_aac_cookie(const uint8_t *extra, size_t size, uint8_t *cookie, size_t capacity);
bool vive_at_layout(const uint8_t *descriptions, size_t bytes, uint8_t *map, size_t capacity,
                    uint64_t channels, uint64_t stride, uint64_t big, uint64_t *mask);
bool vive_at_identity(uint8_t *map, size_t size, uint64_t big);
bool vive_at_pcm(const uint8_t *src, size_t size, uint8_t *dst, size_t capacity,
                 const uint8_t *order, size_t channels_in_map, uint64_t channels,
                 uint64_t frames, uint64_t width, uint64_t big);
bool vive_at_pull_plan(uint64_t eof, uint64_t queued, uint64_t *transfer, uint64_t *count,
                       uint64_t *status, uint64_t *describe);
#endif
#endif
