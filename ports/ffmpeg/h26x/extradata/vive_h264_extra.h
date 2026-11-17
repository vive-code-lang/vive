/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H264_EXTRA_H
#define VIVE_H264_EXTRA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_extra(uint64_t ctx, const uint8_t *src, size_t span, uint64_t size, uint64_t explode,
                    uint64_t padding, uint64_t bad, uint64_t invalid, uint64_t range_error,
                    uint64_t oom, uint64_t *status);
bool vive_avc_extra_escape(const uint8_t *src, size_t len, uint8_t *dst, size_t cap, uint64_t *written);
#endif

bool vaxe_mode(uint64_t ctx, uint64_t mode);
bool vaxe_length_size(uint64_t ctx, uint64_t size);
bool vaxe_open(uint64_t ctx, uint64_t start, uint64_t stored, uint64_t size, uint64_t avc,
               uint64_t *result, uint64_t *count);
bool vaxe_close(uint64_t ctx);
bool vaxe_nal_kind(uint64_t ctx, uint64_t index, uint64_t *kind);
bool vaxe_sps(uint64_t ctx, uint64_t index, uint64_t attempt, uint64_t *result);
bool vaxe_pps(uint64_t ctx, uint64_t index, uint64_t *result);
bool vaxe_report(uint64_t ctx, uint64_t message, uint64_t value);
bool vaxe_escaped_buffer(uint64_t ctx, uint64_t start, uint64_t size, uint64_t capacity,
                        uint64_t *length);
bool vaxe_release_buffer(uint64_t ctx);
#endif
