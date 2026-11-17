/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEVC_TILES_H
#define VIVE_FFMPEG_HEVC_TILES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_tile_axis(uint64_t extent, uint64_t uniform, uint64_t big,
                         uint8_t *widths, size_t width_bytes, uint8_t *bounds, size_t bound_bytes);
bool vive_hevc_tile_column_index(const uint8_t *bounds, size_t bound_bytes, uint64_t big,
                                 uint8_t *index, size_t index_bytes);
bool vive_hevc_tile_scan(const uint8_t *columns, size_t column_bytes,
                         const uint8_t *rows, size_t row_bytes, uint64_t width, uint64_t big,
                         uint8_t *raster, size_t raster_bytes, uint8_t *scan, size_t scan_bytes,
                         uint8_t *ids, size_t id_bytes);
bool vive_hevc_tile_origins(const uint8_t *columns, size_t column_bytes,
                            const uint8_t *rows, size_t row_bytes, uint64_t width, uint64_t big,
                            uint8_t *origins, size_t origin_bytes);
bool vive_hevc_transform_scan(const uint8_t *raster, size_t raster_bytes,
                              uint64_t width, uint64_t bits, uint64_t pitch, uint64_t big,
                              uint8_t *map, size_t map_bytes);
#endif
