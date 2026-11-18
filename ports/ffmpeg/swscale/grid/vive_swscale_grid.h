/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_GRID_H
#define VIVE_SWSCALE_GRID_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_swg_storage_plan(uint64_t sw, uint64_t dw, uint64_t src, uint64_t dst, uint64_t color,
                           uint64_t *scratch, uint64_t *stride, uint64_t *src_bits, uint64_t *dst_bits);
bool vive_swg_byte_unit_table(uint8_t *table, size_t capacity, uint64_t big);

bool vive_swg_chroma(uint64_t ctx, uint64_t src_filter, uint64_t dst_filter, uint64_t sw, uint64_t sh,
                     uint64_t dw, uint64_t dh, uint64_t *flags, uint64_t *horizontal, uint64_t *vertical);
bool vive_swg_origin(uint64_t shift, uint64_t pos, uint64_t *offset);
bool vive_swg_phase(uint64_t sw, uint64_t sh, uint64_t dw, uint64_t dh, uint64_t cw, uint64_t ch,
                    uint64_t tw, uint64_t th, uint64_t flags, uint64_t capabilities,
                    uint64_t src_depth, uint64_t dst_depth, uint64_t *mmx, uint64_t *warning,
                    uint64_t *lx, uint64_t *ly, uint64_t *cx, uint64_t *cy, uint64_t *ok);

bool ff_vive_swg_filter_taps(uint64_t filter, uint64_t axis, uint64_t *luma, uint64_t *chroma);
bool ff_vive_swg_format(uint64_t ctx, uint64_t side, uint64_t *traits, uint64_t *h, uint64_t *v);
bool ff_vive_swg_options(uint64_t ctx, uint64_t *flags, uint64_t *dither);
bool ff_vive_swg_first_grid(uint64_t ctx, uint64_t sx, uint64_t sy, uint64_t dx, uint64_t dy, uint64_t align);
bool ff_vive_swg_flags(uint64_t ctx, uint64_t flags);
bool ff_vive_swg_dither(uint64_t ctx, uint64_t dither);
bool ff_vive_swg_grid(uint64_t ctx, uint64_t sx, uint64_t sy, uint64_t dx, uint64_t drop,
                      uint64_t cw, uint64_t ch, uint64_t tw, uint64_t th);
bool ff_vive_swg_notice(uint64_t ctx, uint64_t event);
#endif
