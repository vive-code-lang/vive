/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RTP_H261_H263_H
#define VIVE_RTP_H261_H263_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_rtp_h261_picture(const uint8_t *src, size_t padded, uint8_t *out, size_t capacity,
                           uint64_t job, uint64_t length);
bool vive_rtp_h263_picture(const uint8_t *src, size_t padded, uint8_t *out, size_t capacity,
                           uint64_t job, uint64_t length);
bool vive_rtp_h263_boundary(const uint8_t *src, size_t padded, uint64_t first, uint64_t end, uint64_t *split);
bool vive_rtp_h263_rfc2190(const uint8_t *src, size_t padded, const uint8_t *info, size_t info_size,
                           uint8_t *out, size_t capacity, uint64_t job, uint64_t writer, uint64_t length);
bool ff_vive_rhleg_stamp(uint64_t job);
bool ff_vive_rhleg_emit(uint64_t job, uint64_t length, uint64_t marker);
bool ff_vive_rhleg_gob_warning(uint64_t job);
bool ff_vive_rhleg_missing_mb(uint64_t job, uint64_t capacity);
bool ff_vive_rhleg_start_bits(uint64_t job, uint64_t writer);
bool ff_vive_rhleg_put(uint64_t writer, uint64_t width, uint64_t value);
bool ff_vive_rhleg_flush_bits(uint64_t writer);
#endif
