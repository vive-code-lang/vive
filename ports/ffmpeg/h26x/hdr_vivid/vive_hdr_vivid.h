/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HDR_VIVID_H
#define VIVE_FFMPEG_HDR_VIVID_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hdr_vivid_t35(const uint8_t *input, size_t readable, uint8_t *metadata, size_t size,
                        const uint8_t *layout, size_t layout_size, uint64_t end, uint64_t cap,
                        uint64_t big_endian);
#endif
