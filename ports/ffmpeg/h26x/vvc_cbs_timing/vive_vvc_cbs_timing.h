/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CBS_TIMING_H
#define VIVE_VVC_CBS_TIMING_H
#include <stdbool.h>
#include <stdint.h>

#define VVT_MEMBER0(name, ...) VVT_##name,
#define VVT_MEMBER1 VVT_MEMBER0
#define VVT_MEMBER2 VVT_MEMBER0
enum VVTMemberID {
#include "vvc_timing_members.inc"
};
#undef VVT_MEMBER0
bool ff_vvt_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define VVT_MEMBER0(name, ...) \
static inline bool ff_vvt_##name(uint64_t job, uint64_t object, uint64_t i, uint64_t j, uint64_t encoding, \
    uint64_t width, uint64_t low, uint64_t high, uint64_t *value) \
{ return ff_vvt_field(job, object, VVT_##name, i, j, encoding, width, low, high, value); }
#include "vvc_timing_members.inc"
#undef VVT_MEMBER0
#undef VVT_MEMBER1
#undef VVT_MEMBER2

bool ff_vvt_bank(uint64_t, uint64_t, uint64_t *);
bool ff_vvt_colour(uint64_t, uint64_t, uint64_t);
bool ff_vvt_chroma_error(uint64_t, uint64_t);
bool ff_vvt_cursor(uint64_t, uint64_t *);
bool ff_vvt_extension(uint64_t, uint64_t *);
bool ff_vvt_ext_size(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vvt_ext_present(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vvt_peek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vvt_tail_error(uint64_t);
bool ff_vvt_alloc(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vvt_payload_byte(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vvt_marker(uint64_t, uint64_t);
bool vive_vvt_dpb(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvt_general(uint64_t, uint64_t);
bool vive_vvt_ols(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvt_range_extension(uint64_t, uint64_t);
bool vive_vvt_vui_default(uint64_t, uint64_t);
bool vive_vvt_vui(uint64_t, uint64_t, uint64_t);
bool vive_vvt_payload_extension(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvt_payload(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvt_first_layer(uint64_t, uint64_t, uint64_t *);
#endif
