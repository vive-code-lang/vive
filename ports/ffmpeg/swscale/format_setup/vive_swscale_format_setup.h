/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_FORMAT_SETUP_H
#define VIVE_SWSCALE_FORMAT_SETUP_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_swt_curves(uint8_t *wide,size_t wide_size,uint8_t *narrow,size_t narrow_size,uint64_t wide_power,uint64_t narrow_power,uint64_t big);
bool vive_swt_matrix(uint8_t *out,size_t n,uint64_t rgb,uint64_t big);
bool vive_swt_jpeg(uint64_t fmt,uint64_t role,uint64_t gray,uint64_t count,uint64_t depth,uint64_t *mapped,uint64_t *full);
bool vive_swt_prepare(uint64_t h,uint64_t small,uint64_t nomem,uint64_t *code);
bool vive_swt_install(uint64_t h,uint64_t small,uint64_t nomem,uint64_t *code);
bool ff_vive_swt_wire(uint64_t role, uint64_t *out);
bool ff_vive_swt_format(uint64_t h, uint64_t side, uint64_t *value, uint64_t *role);
bool ff_vive_swt_publish(uint64_t h,uint64_t side,uint64_t fmt,uint64_t alpha,uint64_t xyz);
bool ff_vive_swt_table_state(uint64_t h,uint64_t *state);
bool ff_vive_swt_copy_matrices(uint64_t h);
bool ff_vive_swt_allocate_tables(uint64_t h,uint64_t entries,uint64_t *ready);
bool ff_vive_swt_attach_tables(uint64_t h,uint64_t small,uint64_t a,uint64_t b,uint64_t d);
bool ff_vive_swt_build_tables(uint64_t h,uint64_t small);
#endif
