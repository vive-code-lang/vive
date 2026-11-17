/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CBS_VPS_H
#define VIVE_VVC_CBS_VPS_H
#include <stdbool.h>
#include <stdint.h>

#define VVP_MEMBER0(name, ...) VVP_##name,
#define VVP_MEMBER1 VVP_MEMBER0
#define VVP_MEMBER2 VVP_MEMBER0
enum VVPMemberID {
#include "vvc_vps_members.inc"
};
#undef VVP_MEMBER0
bool ff_vvp_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define VVP_MEMBER0(name, ...) \
static inline bool ff_vvp_##name(uint64_t job, uint64_t object, uint64_t i, uint64_t j, uint64_t encoding, \
    uint64_t width, uint64_t low, uint64_t high, uint64_t *value) \
{ return ff_vvp_field(job, object, VVP_##name, i, j, encoding, width, low, high, value); }
#include "vvc_vps_members.inc"
#undef VVP_MEMBER0
#undef VVP_MEMBER1
#undef VVP_MEMBER2

bool ff_vvp_layer_order(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vvp_ols_mode(uint64_t);
bool ff_vvp_begin(uint64_t, uint64_t);
bool ff_vvp_invalid(uint64_t);
bool ff_vvp_position(uint64_t, uint64_t *);
bool ff_vvp_alignment(uint64_t);
bool ff_vvp_profile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vvp_dpb(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vvp_general(uint64_t, uint64_t);
bool ff_vvp_reserve_timing(uint64_t, uint64_t, uint64_t);
bool ff_vvp_timing(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vvp_extra(uint64_t, uint64_t);
bool ff_vvp_end(uint64_t);
bool vive_vvps_vps(uint64_t, uint64_t);
bool vive_vvps_multilayer(uint64_t, uint64_t, uint64_t *);
#endif
