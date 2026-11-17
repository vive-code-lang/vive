/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RTP_H26X_ENCODE_H
#define VIVE_RTP_H26X_ENCODE_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool vive_rtp_h26x_fragment_type(uint64_t first, uint64_t hevc, uint64_t *indicator, uint64_t *kind);
bool vive_rtp_h26x_packet(const uint8_t *data, size_t size, uint8_t *packet, size_t capacity,
                         uint64_t job, uint64_t hevc, uint64_t mode0, uint64_t width);
bool ff_vive_rh26_begin(uint64_t job, uint64_t *count);
bool ff_vive_rh26_stage(uint64_t job, uint64_t size, uint64_t count);
bool ff_vive_rh26_buffered(uint64_t job, uint64_t at, uint64_t size, uint64_t marker);
bool ff_vive_rh26_original(uint64_t job, uint64_t at, uint64_t size, uint64_t marker);
bool ff_vive_rh26_describe(uint64_t job, uint64_t type, uint64_t size, uint64_t marker);
bool ff_vive_rh26_oversized(uint64_t job, uint64_t size, uint64_t mode0);
#endif
