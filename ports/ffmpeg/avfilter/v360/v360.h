/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_V360_H
#define VIVE_FFMPEG_V360_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_v360_interpolation(uint64_t method, uint64_t *side, uint64_t *samples, uint64_t *weight_bytes);
bool vive_v360_kernel(const uint8_t *xy, size_t xy_size, uint8_t *u, size_t u_size,
                      uint8_t *v, size_t v_size, uint8_t *weights, size_t weight_size,
                      uint8_t *scratch, size_t scratch_size, uint64_t method,
                      uint64_t du, uint64_t dv, uint64_t big);
bool vive_v360_remap_row(uint8_t *dst, size_t dst_size, const uint8_t *u, size_t u_size,
                         const uint8_t *v, size_t v_size, const uint8_t *weights, size_t weight_size,
                         uint64_t src, uint64_t width, uint64_t stride, uint64_t taps,
                         uint64_t bytes, uint64_t big);
bool vive_v360_remap_slice(uint64_t job, uint64_t index, uint64_t workers, uint64_t eyes, uint64_t planes);

bool vive_v360_project(uint64_t kind, uint64_t i, uint64_t j, uint64_t width, uint64_t height,
                       uint64_t range_h, uint64_t range_v, uint64_t fov_h, uint64_t fov_v,
                       uint64_t *x, uint64_t *y, uint64_t *z, uint64_t *visible);

bool vive_v360_unproject(uint8_t *u, size_t u_size, uint8_t *v, size_t v_size, uint64_t kind,
                         uint64_t x, uint64_t y, uint64_t z, uint64_t width, uint64_t height,
                         uint64_t range_h, uint64_t range_v, uint64_t fov_h, uint64_t fov_v,
                         uint64_t big, uint64_t *du, uint64_t *dv, uint64_t *visible);

bool vive_v360_cube_project(const uint8_t *order, size_t order_size, const uint8_t *rotation, size_t rotation_size,
                            uint64_t kind, uint64_t i, uint64_t j, uint64_t width, uint64_t height,
                            uint64_t fixed_pad, uint64_t pad, uint64_t big, uint64_t *x, uint64_t *y, uint64_t *z);
bool vive_v360_cube_unproject(const uint8_t *order, size_t order_size, const uint8_t *rotation, size_t rotation_size,
                              uint8_t *u, size_t u_size, uint8_t *v, size_t v_size, uint64_t kind,
                              uint64_t x, uint64_t y, uint64_t z, uint64_t width, uint64_t height,
                              uint64_t fixed_pad, uint64_t pad, uint64_t big, uint64_t *du, uint64_t *dv);

bool vive_v360_atlas_project(uint64_t kind, uint64_t i, uint64_t j, uint64_t width, uint64_t height,
                             uint64_t range_h, uint64_t range_v, uint64_t fixed, uint64_t pad,
                             uint64_t *x, uint64_t *y, uint64_t *z, uint64_t *visible);
bool vive_v360_atlas_unproject(const uint8_t *order, size_t order_size, const uint8_t *rotation, size_t rotation_size,
                               uint8_t *u, size_t u_size, uint8_t *v, size_t v_size, uint64_t kind,
                               uint64_t x, uint64_t y, uint64_t z, uint64_t width, uint64_t height,
                               uint64_t range_h, uint64_t range_v, uint64_t fixed, uint64_t pad,
                               uint64_t big, uint64_t *du, uint64_t *dv);

bool ff_v360_source_pixel(uint64_t src, uint64_t offset, uint64_t bytes, uint64_t *pixel);
bool ff_v360_plane_view(uint64_t job, uint64_t eye, uint64_t plane, uint64_t *height, uint64_t *has_mask);
bool ff_v360_map_line(uint64_t job, uint64_t y, uint64_t table_row);
bool ff_v360_mask_line(uint64_t job, uint64_t y, uint64_t table_row);
#endif
