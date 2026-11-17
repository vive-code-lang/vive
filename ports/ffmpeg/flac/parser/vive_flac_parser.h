/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FLAC_PARSER_H
#define VIVE_FLAC_PARSER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_flac_parser_step(const uint8_t *input, size_t input_view,
                           uint8_t *state, size_t state_size,
                           uint8_t *markers, size_t marker_capacity,
                           const uint8_t *fifo, size_t fifo_size,
                           uint8_t *reply, size_t reply_size,
                           uint64_t actual_size, uint64_t complete, uint64_t use_codec_ts,
                           uint64_t current_rate, uint64_t previous_channels, uint64_t layout_specified,
                           uint64_t begin, uint64_t storage_failed);
#endif
#endif
