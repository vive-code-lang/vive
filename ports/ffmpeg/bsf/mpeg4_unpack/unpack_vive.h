/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPEG4_UNPACK_H
#define VIVE_MPEG4_UNPACK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_unpack_take(uint64_t job, uint64_t *raw);
bool ff_vive_unpack_store(uint64_t job, uint64_t raw);
bool ff_vive_unpack_release(uint64_t raw);
bool ff_vive_unpack_tail(uint64_t job, uint64_t at, uint64_t *raw, uint64_t *error);
bool ff_vive_unpack_exchange(uint64_t job, uint64_t raw, uint64_t *next, uint64_t *size);
bool ff_vive_unpack_truncate(uint64_t job, uint64_t at);
bool ff_vive_unpack_writable(uint64_t job, uint64_t at, uint64_t *error);
bool ff_vive_unpack_notice(uint64_t job, uint64_t event, uint64_t count);
bool ff_vive_unpack_config_notice(uint64_t job);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_unpack_scan(const uint8_t *data, size_t size, uint64_t *marker, uint64_t *count, uint64_t *second);
bool vive_unpack_clear_marker(uint8_t *data, size_t size, uint64_t position);
bool vive_unpack_config(const uint8_t *src, size_t n, uint8_t *dst, size_t cap, uint64_t job);
bool vive_unpack_packet(uint64_t job, uint64_t size, uint64_t marker, uint64_t count,
                        uint64_t second, uint64_t *status);
bool vive_unpack_flush(uint64_t job);
#endif
#endif
