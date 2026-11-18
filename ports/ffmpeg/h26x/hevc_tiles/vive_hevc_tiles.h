/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEVC_TILES_H
#define VIVE_FFMPEG_HEVC_TILES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_tile_setup(uint64_t tables, uint64_t columns, uint64_t rows,
                          uint64_t width, uint64_t height, uint64_t mask,
                          uint64_t log_ctb, uint64_t log_tb, uint64_t uniform,
                          uint64_t have_columns, uint64_t have_rows,
                          uint64_t no_memory, uint64_t invalid, uint64_t *status);
bool vive_hevc_tile_axes(uint64_t width, uint64_t height, uint64_t uniform, uint64_t big,
                         uint8_t *columns, size_t column_bytes, uint8_t *rows, size_t row_bytes,
                         uint8_t *col_bounds, size_t col_bound_bytes, uint8_t *row_bounds,
                         size_t row_bound_bytes, uint8_t *index, size_t index_bytes);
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

#define FF_VIVE_HTILE_TABLES(F) \
    F(col_bd) F(row_bd) F(col_idxX) F(column_width) F(row_height) \
    F(ctb_addr_rs_to_ts) F(ctb_addr_ts_to_rs) F(tile_id) F(min_tb_addr_zs_tab) F(tile_pos_rs)
#define HTILE_DECLARE(field) bool ff_vive_htile_alloc_##field(uint64_t, uint64_t, uint64_t *);
FF_VIVE_HTILE_TABLES(HTILE_DECLARE)
#undef HTILE_DECLARE

bool ff_vive_htile_axes(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_htile_scan(uint64_t, uint64_t);
bool ff_vive_htile_origins(uint64_t, uint64_t);
bool ff_vive_htile_origin(uint64_t, uint64_t);
bool ff_vive_htile_transform(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
