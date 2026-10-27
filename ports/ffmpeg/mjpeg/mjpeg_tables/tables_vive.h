/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MJPEG_TABLES_H
#define VIVE_MJPEG_TABLES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_jpeg_quant_zero(uint64_t job, uint64_t used, uint64_t explode);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jpeg_marker_length(const uint8_t *src, size_t n, uint64_t *used,
                             uint64_t *declared, uint64_t *payload, uint64_t *valid);
bool vive_jpeg_restart(const uint8_t *src, size_t n, uint64_t *used, uint64_t *interval, uint64_t *valid);
bool vive_jpeg_find_marker(const uint8_t *src, size_t n, uint64_t *used, uint64_t *marker);
bool vive_jpeg_unescape(const uint8_t *src, size_t n, uint8_t *dst, size_t dst_size,
                        uint64_t padding, uint64_t *used, uint64_t *written);
bool vive_jpeg_unescape_ls(const uint8_t *src, size_t n, uint8_t *dst, size_t dst_size,
                           uint64_t padding, uint64_t *used, uint64_t *written);
bool vive_jpeg_quant_header(const uint8_t *src, size_t n, uint64_t *action,
                            uint64_t *wide, uint64_t *id);
bool vive_jpeg_quant_values(const uint8_t *src, size_t n, uint8_t *dst, size_t size,
                            uint64_t wide, uint64_t big, uint64_t explode, uint64_t job,
                            uint64_t *used, uint64_t *scale, uint64_t *refused);
bool vive_jpeg_huff_header(const uint8_t *src, size_t n, uint64_t *action,
                           uint64_t *kind, uint64_t *id, uint64_t *count, uint64_t *used);
bool vive_jpeg_huff_save(const uint8_t *src, size_t n, uint8_t *lengths, size_t nl,
                         uint8_t *values, size_t nv, uint64_t count);
#endif
#endif
