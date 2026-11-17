/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FORMAT_NAL_H
#define VIVE_FFMPEG_FORMAT_NAL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_format_nal_start(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_format_nal_packet(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_format_nal_list(uint64_t, uint64_t);
bool vive_format_nal_mp4(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_format_nal_rbsp(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_format_nal_length(uint64_t, uint64_t);
bool ff_vive_format_nal_write(uint64_t, uint64_t, uint64_t);
bool ff_vive_format_nal_append(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_format_nal_item(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_format_nal_range(uint64_t *);
#endif
