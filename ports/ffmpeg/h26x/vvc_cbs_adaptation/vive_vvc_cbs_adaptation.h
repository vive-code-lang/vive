/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CBS_ADAPTATION_H
#define VIVE_VVC_CBS_ADAPTATION_H
#include <stdbool.h>
#include <stdint.h>

#define VVA_MEMBER0(name, ...) VVA_##name,
#define VVA_MEMBER1 VVA_MEMBER0
#define VVA_MEMBER2 VVA_MEMBER0
enum VVAMemberID {
#include "vvc_aps_members.inc"
};
#undef VVA_MEMBER0
bool ff_vva_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define VVA_MEMBER0(name, ...) \
static inline bool ff_vva_##name(uint64_t job, uint64_t object, uint64_t i, uint64_t j, uint64_t encoding, \
    uint64_t width, uint64_t low, uint64_t high, uint64_t *value) \
{ return ff_vva_field(job, object, VVA_##name, i, j, encoding, width, low, high, value); }
#include "vvc_aps_members.inc"
#undef VVA_MEMBER0
#undef VVA_MEMBER1
#undef VVA_MEMBER2

bool ff_vva_begin(uint64_t, uint64_t, uint64_t);
bool ff_vva_extra(uint64_t, uint64_t);
bool ff_vva_end(uint64_t);
bool ff_vva_invalid(uint64_t);
bool vive_vva_aps(uint64_t, uint64_t, uint64_t);
bool vive_vva_id_limit(uint64_t, uint64_t *);
#endif
