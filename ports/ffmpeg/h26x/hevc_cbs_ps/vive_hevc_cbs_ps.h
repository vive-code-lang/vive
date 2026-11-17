/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_CBS_PS_H
#define VIVE_HEVC_CBS_PS_H
#include <stdbool.h>
#include <stdint.h>

/* A selector is a compile-time constant in exported code. The same member
 * declaration gives it a name in Surface and an ABI projection in FFmpeg. */
#define HPS_MEMBER0(name, ...) HPS_BIND(name)
#define HPS_MEMBER1 HPS_MEMBER0
#define HPS_MEMBER2 HPS_MEMBER0
#define HPS_MEMBER3 HPS_MEMBER0
#define HPS_MEMBER4 HPS_MEMBER0
#define HPS_MEMBER5 HPS_MEMBER0
#define HPS_LABEL HPS_MEMBER0
#define HPS_BIND(name) HPS_##name,
enum HPSSelector {
#include "hevc_ps_members.inc"
};
#undef HPS_BIND
#define HPS_BIND(name) static inline bool ff_hps_id_##name(uint64_t *id) { *id = HPS_##name; return true; }
#include "hevc_ps_members.inc"
#undef HPS_BIND
#undef HPS_LABEL
#undef HPS_MEMBER0
#undef HPS_MEMBER1
#undef HPS_MEMBER2
#undef HPS_MEMBER3
#undef HPS_MEMBER4
#undef HPS_MEMBER5

bool vive_hps_profile_bit(uint64_t, uint64_t, uint64_t *);
bool vive_hps_vps(uint64_t, uint64_t);
bool vive_hps_sps(uint64_t, uint64_t);
bool vive_hps_pps(uint64_t, uint64_t);
bool vive_hps_st_ref_pic_set(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_hps_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_hps_location(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hps_value(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hps_store(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_hps_writing(uint64_t, uint64_t *);
bool ff_hps_mismatch(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_hps_fixed(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_hps_header(uint64_t, uint64_t);
bool ff_hps_notice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_hps_unsupported(uint64_t);
bool ff_hps_lookup(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hps_active(uint64_t, uint64_t, uint64_t *);
bool ff_hps_set_active(uint64_t, uint64_t, uint64_t);
bool ff_hps_nal(uint64_t, uint64_t, uint64_t);
bool ff_hps_extension(uint64_t, uint64_t);
bool ff_hps_trailing(uint64_t);
bool ff_hps_bad_reference(uint64_t);
#endif
