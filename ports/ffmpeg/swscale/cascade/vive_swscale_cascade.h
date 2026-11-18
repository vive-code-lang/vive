/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_CASCADE_H
#define VIVE_SWSCALE_CASCADE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_swk_opaque(uint64_t alpha, uint64_t rgb, uint64_t planar, uint64_t floating, uint64_t count, uint64_t depth, uint64_t step, uint64_t red, uint64_t blue, uint64_t h, uint64_t v, uint64_t *role);
bool vive_swk_curve(uint8_t *table, size_t size, uint64_t exponent, uint64_t big);
bool vive_swk_early(uint64_t request, uint64_t unscaled, uint64_t nomem, uint64_t *result);
bool vive_swk_blend(uint64_t request, uint64_t format, uint64_t unscaled, uint64_t filtered, uint64_t invalid, uint64_t *result);
bool vive_swk_direct(uint64_t request, uint64_t unscaled, uint64_t filtered, uint64_t flags, uint64_t *result);
bool vive_swk_fallback(uint64_t request, uint64_t status, uint64_t use_cascade, uint64_t invalid, uint64_t nomem, uint64_t *result);
bool ff_vive_swk_wire(uint64_t role, uint64_t *format);
bool ff_vive_swk_view(uint64_t r, uint64_t *sw, uint64_t *sh, uint64_t *dw, uint64_t *dh,
                      uint64_t *sf, uint64_t *df, uint64_t *properties);
bool ff_vive_swk_image(uint64_t r, uint64_t index, uint64_t w, uint64_t h, uint64_t fmt, uint64_t *code);
bool ff_vive_swk_open(uint64_t r, uint64_t i, uint64_t sw, uint64_t sh, uint64_t sf,
                      uint64_t dw, uint64_t dh, uint64_t df, uint64_t filters, uint64_t *child);
bool ff_vive_swk_allocate(uint64_t r, uint64_t i, uint64_t sw, uint64_t sh, uint64_t sf,
                          uint64_t dw, uint64_t dh, uint64_t df, uint64_t *child);
bool ff_vive_swk_initialize(uint64_t r, uint64_t child, uint64_t filters, uint64_t *code);
bool ff_vive_swk_child_options(uint64_t r, uint64_t child, uint64_t ranges);
bool ff_vive_swk_main(uint64_t r, uint64_t index);
bool ff_vive_swk_clear(uint64_t r, uint64_t index);
bool ff_vive_swk_gamma_value(uint64_t r, uint64_t value);
bool ff_vive_swk_gamma_stage(uint64_t child);
bool ff_vive_swk_own_curve(uint64_t child, uint64_t inverse, uint64_t exponent, uint64_t *ready);
bool ff_vive_swk_rebuild_gamma(uint64_t child, uint64_t *code);
bool ff_vive_swk_destroy(uint64_t r, uint64_t i);
bool ff_vive_swk_opaque_format(uint64_t r, uint64_t *fmt);
bool ff_vive_swk_converter(uint64_t r, uint64_t alpha, uint64_t *present);
bool ff_vive_swk_show_converter(uint64_t r, uint64_t alpha);
#endif
