/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CODEC_SELECTION_H
#define VIVE_CODEC_SELECTION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_cset_equal(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t *result);
bool vive_cset_find(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_cset_initialize(uint64_t *result);
bool vive_cset_next(uint64_t x0, uint64_t *result);
bool ff_vive_cset_advance(uint64_t, uint64_t);
bool ff_vive_cset_at(uint64_t, uint64_t *);
bool ff_vive_cset_attributes(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cset_callback(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cset_capacity(uint64_t *);
bool ff_vive_cset_check(uint64_t);
bool ff_vive_cset_cursor(uint64_t, uint64_t *);
bool ff_vive_cset_descriptor(uint64_t, uint64_t *);
bool ff_vive_cset_fill(uint64_t, uint64_t);
bool ff_vive_cset_inside(uint64_t *);
bool ff_vive_cset_mark(uint64_t);
bool ff_vive_cset_names_equal(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cset_once(void);
bool ff_vive_cset_pixels(uint64_t, uint64_t *);
bool ff_vive_cset_public(uint64_t, uint64_t *);
#endif
