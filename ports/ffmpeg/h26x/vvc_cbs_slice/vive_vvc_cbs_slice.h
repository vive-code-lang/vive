/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CBS_SLICE_H
#define VIVE_VVC_CBS_SLICE_H
#include <stdbool.h>
#include <stdint.h>
#define VVSH_FIELD(name, ...) VVSH_##name,
enum VVSHField {
#include "vvc_slice_members.inc"
};
#undef VVSH_FIELD

bool ff_vvsh_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define VVSH_FIELD(name, ...) \
static inline bool ff_vvsh_##name(uint64_t h, uint64_t i, uint64_t coding, uint64_t width, \
                                  uint64_t low, uint64_t high, uint64_t *out) \
{ return ff_vvsh_field(h, VVSH_##name, i, coding, width, low, high, out); }
#include "vvc_slice_members.inc"
#undef VVSH_FIELD

bool ff_vvsh_begin(uint64_t, uint64_t *);
bool ff_vvsh_picture(uint64_t, uint64_t, uint64_t *);
bool ff_vvsh_lookup(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vvsh_lists(uint64_t, uint64_t);
bool ff_vvsh_entries(uint64_t, uint64_t, uint64_t *);
bool ff_vvsh_weights(uint64_t);
bool ff_vvsh_align(uint64_t);
bool ff_vvsh_error(uint64_t, uint64_t, uint64_t);

bool vive_vvsh_address_width(uint64_t, uint64_t *);
bool vive_vvsh_slice(uint64_t, uint64_t);
#endif
