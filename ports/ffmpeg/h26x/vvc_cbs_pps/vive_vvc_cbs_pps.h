/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_PPS_H
#define VIVE_VVC_PPS_H
#include <stdbool.h>
#include <stdint.h>
#define VPQ_MEMBER0(n, ...) VPQ_##n,
#define VPQ_MEMBER1 VPQ_MEMBER0
#define VPQ_MEMBER2 VPQ_MEMBER0
enum VPQMember {
#include "vvc_pps_members.inc"
};
#undef VPQ_MEMBER0
bool ff_vpq_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define VPQ_MEMBER0(n, ...) \
static inline bool ff_vpq_##n(uint64_t job, uint64_t o, uint64_t i, uint64_t j, uint64_t encoding, \
                              uint64_t width, uint64_t low, uint64_t high, uint64_t *result) \
{ return ff_vpq_field(job, o, VPQ_##n, i, j, encoding, width, low, high, result); }
#include "vvc_pps_members.inc"
#undef VPQ_MEMBER0
#undef VPQ_MEMBER1
#undef VPQ_MEMBER2

bool ff_vpq_heading(uint64_t);
bool ff_vpq_lookup(uint64_t, uint64_t, uint64_t *);
bool ff_vpq_nal(uint64_t, uint64_t, uint64_t);
bool ff_vpq_end(uint64_t, uint64_t);
bool ff_vpq_extension(uint64_t, uint64_t);
bool ff_vpq_notice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vpq_ctu_get(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vpq_ctu_set(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vv_pps(uint64_t, uint64_t);
bool vive_vvc_ctu_extent(uint64_t, uint64_t, uint64_t *);
#endif
