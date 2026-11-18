/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_PALETTE_H
#define VIVE_VVC_PALETTE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_palette_decode(uint64_t x0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t *result);
bool vive_vvc_palette_paint(uint64_t x0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t *result);
bool vive_vvc_palette_position(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result0, uint64_t *result1);

bool ff_vive_vpl_above(uint64_t, uint64_t *);
bool ff_vive_vpl_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpl_chroma_offset(uint64_t);
bool ff_vive_vpl_chroma_qp(uint64_t);
bool ff_vive_vpl_code_index(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpl_copy_run(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpl_count(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpl_escape(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpl_luma_qp(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpl_mark(uint64_t, uint64_t);
bool ff_vive_vpl_paint(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpl_present(uint64_t, uint64_t *);
bool ff_vive_vpl_qp_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vpl_raster(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vpl_run(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpl_shift(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vpl_transpose(uint64_t, uint64_t *);
bool ff_vive_vpl_unit(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vpl_value(uint64_t, uint64_t, uint64_t *);
#endif
