/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SRT_CALLS_H
#define VIVE_SRT_CALLS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_srt_header(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_srt_packet(uint64_t, uint64_t, uint8_t *, size_t, const uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_srt_scale(uint64_t, uint64_t);
bool ff_vive_srt_invalid_codec(uint64_t, uint64_t);
bool ff_vive_srt_warn_time(uint64_t, uint64_t);
bool ff_vive_srt_write_piece(uint64_t, uint64_t, uint64_t);
bool ff_vive_srt_write_data(uint64_t);
bool ff_vive_srt_live_index(uint64_t, uint64_t *);
bool ff_vive_srt_publish_index(uint64_t, uint64_t);
#endif
