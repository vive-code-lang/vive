/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_console_packet(const uint8_t *src, size_t size, uint64_t mode,
                         uint64_t channels, uint64_t align, uint64_t has_extra,
                         uint64_t *allocated, uint64_t *samples, uint64_t *used,
                         uint64_t *rounds, uint64_t *span);
bool vive_console_plane(const uint8_t *src, size_t size,
                        const uint8_t *extra, size_t extra_size,
                        uint8_t *dst, size_t capacity,
                        uint64_t mode, uint64_t channels, uint64_t lane,
                        uint64_t round, uint64_t span, uint64_t samples,
                        uint64_t has_extra, uint64_t has_status, uint64_t big,
                        uint64_t history, uint64_t prior, uint64_t *last,
                        uint64_t *older, uint64_t *valid);
