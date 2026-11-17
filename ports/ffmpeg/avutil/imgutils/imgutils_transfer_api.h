/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IMGUTILS_TRANSFER_API_H
#define VIVE_IMGUTILS_TRANSFER_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_img_stream_width(uint64_t width, uint64_t src_pitch, uint64_t dst_pitch,
                           uint64_t granule, uint64_t *copied);
bool vive_img_extent(uint64_t pitch, uint64_t width, uint64_t rows, uint64_t *first, uint64_t *size);
bool vive_img_rows(const uint8_t *prefix, size_t before, const uint8_t *suffix, size_t after,
                   uint8_t *dst, size_t size, uint64_t middle, uint64_t shared,
                   uint64_t first, uint64_t src_pitch, uint64_t start, uint64_t dst_pitch,
                   uint64_t width, uint64_t count);
bool vive_img_pack_palette(const uint8_t *prefix, size_t before, const uint8_t *suffix, size_t after,
                           uint8_t *dst, size_t size, uint64_t middle, uint64_t shared, uint64_t big);
bool vive_img_copy_image(const uint8_t *components, size_t size, uint64_t stride, uint64_t big,
                         uint64_t plane_field, uint64_t n, uint64_t flags, uint64_t sub,
                         uint64_t job, uint64_t width, uint64_t height);
bool vive_img_pack_image(const uint8_t *components, size_t extent, uint64_t stride, uint64_t big,
                         uint64_t plane_field, uint64_t n, uint64_t flags, uint64_t sub,
                         uint64_t job, uint64_t width, uint64_t height, uint64_t align,
                         uint64_t capacity, uint64_t size);

bool vive_img_pack_live(uint64_t job, uint64_t plane, uint64_t address, uint64_t start,
                        uint64_t pitch, uint64_t width, uint64_t rows);
bool ff_vive_img_live_row(uint64_t job, uint64_t plane, uint64_t address, uint64_t start,
                          uint64_t width, uint64_t *next);

bool ff_vive_img_linesize(uint64_t job, uint64_t width, uint64_t plane, uint64_t *size);
bool ff_vive_img_copy_plane(uint64_t job, uint64_t plane, uint64_t width, uint64_t rows);
bool ff_vive_img_copy_palette(uint64_t job);
bool ff_vive_img_log_linesize(void);
bool ff_vive_img_prepare_lines(uint64_t job, uint64_t width);
bool ff_vive_img_packed_line(uint64_t job, uint64_t plane, uint64_t *width);
bool ff_vive_img_pack_plane(uint64_t job, uint64_t plane, uint64_t start,
                            uint64_t pitch, uint64_t width, uint64_t rows);
bool ff_vive_img_palette_at(uint64_t job, uint64_t start);
#endif
