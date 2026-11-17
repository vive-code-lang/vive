/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TESTSRC_H
#define VIVE_TESTSRC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_allrgb_row(uint8_t *, size_t, uint64_t);
bool vive_allyuv_row(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);

bool vive_allrgb_init(uint64_t, uint64_t, uint64_t);
bool vive_allrgb_config(uint64_t, uint64_t, uint64_t);
bool vive_allrgb_paint(uint64_t);
bool vive_testsrc_uninit(uint64_t);
bool vive_testsrc_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_allrgb_start(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_allrgb_configured(uint64_t, uint64_t, uint64_t);
bool ff_vive_allrgb_map(uint64_t);
bool ff_vive_testsrc_wanted(uint64_t, uint64_t *);
bool ff_vive_testsrc_end(uint64_t, uint64_t, uint64_t);
bool ff_vive_testsrc_drop_cache(uint64_t);
bool ff_vive_testsrc_drop_lut(uint64_t);
bool ff_vive_testsrc_reset(uint64_t);
bool ff_vive_testsrc_get_frame(uint64_t, uint64_t *);
bool ff_vive_testsrc_store_cache(uint64_t, uint64_t);
bool ff_vive_testsrc_clone(uint64_t, uint64_t *);
bool ff_vive_testsrc_free(uint64_t);
bool ff_vive_testsrc_fill(uint64_t, uint64_t);
bool ff_vive_allrgb_row_at(uint64_t, uint64_t, uint64_t);
bool ff_vive_testsrc_flags(uint64_t, uint64_t *);
bool ff_vive_testsrc_stamp(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_testsrc_advance(uint64_t, uint64_t, uint64_t);
bool ff_vive_testsrc_advance_limit(uint64_t, uint64_t);
bool ff_vive_testsrc_send(uint64_t, uint64_t, uint64_t *);
bool vive_hald_side(uint64_t, uint64_t *);
bool vive_hald_paint(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_chart_dimensions(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_chart_paint(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_hald_samples(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hald_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_chart_tile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_spectrum_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_spectrum_row(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_spectrum_paint(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_bar_span(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_bars_paint(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_bar_fill(uint8_t *, size_t, uint64_t);
bool vive_zone_samples(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t x18, uint64_t x19, uint64_t x20, uint64_t x21, uint64_t x22, uint64_t x23, uint64_t x24, uint64_t x25, uint64_t x26);
bool vive_zone_lut(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_zone_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_zone_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ramp_paint(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11);
bool vive_ramp_line(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8);
bool ff_vive_ramp_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_classic_paint(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6);
bool vive_classic_row(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6);
bool ff_vive_classic_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_classic_span(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_motion_noise(uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result);
bool vive_motion_paint(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8);
bool ff_vive_motion_box(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_motion_noise(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_motion_glyph(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
