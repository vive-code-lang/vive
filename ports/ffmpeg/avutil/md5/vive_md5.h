/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MD5_H
#define VIVE_FFMPEG_MD5_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_av_md5_init(uint8_t *ctx, size_t size, uint64_t big);
bool vive_av_md5_update(uint8_t *ctx, size_t size, const uint8_t *src, size_t length,
                        uint64_t big, uint64_t alignment);
bool vive_av_md5_update_overlap(uint8_t *ctx, size_t size, const uint8_t *prefix, size_t before,
                                const uint8_t *suffix, size_t after, uint8_t *tmp, size_t capacity,
                                uint64_t start, uint64_t shared, uint64_t big, uint64_t alignment);
bool vive_av_md5_finish(uint8_t *ctx, size_t size, uint64_t big);
bool vive_av_md5_digest(const uint8_t *prefix, size_t before, uint8_t *dst, size_t size,
                        const uint8_t *suffix, size_t after, uint64_t start, uint64_t shared,
                        uint64_t big);
#endif
