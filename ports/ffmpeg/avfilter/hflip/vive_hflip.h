/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HFLIP_H
#define VIVE_HFLIP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hflip_query(uint64_t job, uint64_t excluded, uint64_t *status);
bool vive_hflip_config(uint64_t ctx, uint64_t width, uint64_t height, uint64_t hsub, uint64_t vsub,
                       uint64_t flags, uint64_t bayer, uint64_t planes, uint64_t *configured);
bool vive_hflip_frame(uint64_t job, uint64_t raw, uint64_t pal, uint64_t height, uint64_t threads,
                      uint64_t nomem, uint64_t invalid, uint64_t *status);
bool vive_hflip_slice(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                      uint64_t origin, uint64_t stride, uint64_t out, uint64_t pitch,
                      uint64_t width, uint64_t step, uint64_t height, uint64_t job, uint64_t jobs, uint64_t *rows);
bool vive_hflip_palette(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                        uint64_t origin, uint64_t out, uint64_t *copied);
bool vive_hflip_partition(uint64_t height, uint64_t job, uint64_t jobs, uint64_t *first, uint64_t *stop);
bool ff_vive_hflip_desc(uint64_t fmt, uint64_t *flags, uint64_t *hsub, uint64_t *vsub, uint64_t *first, uint64_t *second);
bool ff_vive_hflip_append(uint64_t job, uint64_t fmt, uint64_t *status);
bool ff_vive_hflip_install(uint64_t job, uint64_t *status);
bool ff_vive_hflip_step(uint64_t ctx, uint64_t i, uint64_t *step);
bool ff_vive_hflip_set(uint64_t ctx, uint64_t i, uint64_t width, uint64_t height, uint64_t step, uint64_t group);
bool ff_vive_hflip_alloc(uint64_t job, uint64_t *raw);
bool ff_vive_hflip_props(uint64_t dst, uint64_t src, uint64_t *status);
bool ff_vive_hflip_palette_views(uint64_t job, uint64_t src, uint64_t dst);
bool ff_vive_hflip_count(uint64_t job, uint64_t *count);
bool ff_vive_hflip_view(uint64_t job, uint64_t plane, uint64_t output, uint64_t *base,
                        uint64_t *width, uint64_t *rows, uint64_t *pitch);
bool ff_vive_hflip_row_borrow(uint64_t job, uint64_t plane, uint64_t kind);
bool ff_vive_hflip_palette(uint64_t job);
bool ff_vive_hflip_plane(uint64_t job, uint64_t src, uint64_t i, uint64_t *width, uint64_t *height, uint64_t *step, uint64_t *group);
bool ff_vive_hflip_attach(uint64_t job, uint64_t i, uint64_t src, uint64_t dst, uint64_t width, uint64_t height, uint64_t step);
bool ff_vive_hflip_execute(uint64_t job, uint64_t jobs);
bool ff_vive_hflip_free(uint64_t raw);
bool ff_vive_hflip_send(uint64_t job, uint64_t raw, uint64_t *status);
#endif
