/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CBS_PICTURE_H
#define VIVE_VVC_CBS_PICTURE_H
#include <stdbool.h>
#include <stdint.h>

#define VPH_MEMBER0(name, ...) VPH_##name,
#define VPH_MEMBER1 VPH_MEMBER0
#define VPH_MEMBER2 VPH_MEMBER0
enum VPHMemberID {
#include "vvc_picture_members.inc"
};
#undef VPH_MEMBER0
bool ff_vph_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define VPH_MEMBER0(name, ...) \
static inline bool ff_vph_##name(uint64_t job, uint64_t object, uint64_t i, uint64_t j, uint64_t encoding, \
    uint64_t width, uint64_t low, uint64_t high, uint64_t *value) \
{ return ff_vph_field(job, object, VPH_##name, i, j, encoding, width, low, high, value); }
#include "vvc_picture_members.inc"
#undef VPH_MEMBER0
#undef VPH_MEMBER1
#undef VPH_MEMBER2

bool ff_vph_parameter(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vph_ref_count(uint64_t, uint64_t, uint64_t *);
bool ff_vph_refs(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vph_weights(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vph_header(uint64_t, uint64_t);
bool vive_vph_poc_width(uint64_t, uint64_t *);
#endif
