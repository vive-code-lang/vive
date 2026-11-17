/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_SPS_H
#define VIVE_VVC_SPS_H
#include <stdbool.h>
#include <stdint.h>
#define VSQ_MEMBER0(n, ...) VSQ_##n,
#define VSQ_MEMBER1 VSQ_MEMBER0
#define VSQ_MEMBER2 VSQ_MEMBER0
enum VSQMember {
#include "vvc_sps_members.inc"
};
#undef VSQ_MEMBER0
bool ff_vsq_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define VSQ_MEMBER0(n, ...) \
static inline bool ff_vsq_##n(uint64_t job, uint64_t o, uint64_t i, uint64_t j, uint64_t encoding, \
                              uint64_t width, uint64_t low, uint64_t high, uint64_t *result) \
{ return ff_vsq_field(job, o, VSQ_##n, i, j, encoding, width, low, high, result); }
#include "vvc_sps_members.inc"
#undef VSQ_MEMBER0
#undef VSQ_MEMBER1
#undef VSQ_MEMBER2

bool ff_vsq_heading(uint64_t);
bool ff_vsq_lookup_vps(uint64_t, uint64_t, uint64_t *);
bool ff_vsq_allocate_vps(uint64_t, uint64_t *);
bool ff_vsq_install_vps(uint64_t, uint64_t);
bool ff_vsq_alignment(uint64_t, uint64_t *);
bool ff_vsq_alignment_zero(uint64_t);
bool ff_vsq_invalid(uint64_t);
bool ff_vsq_report_subpic_id(uint64_t, uint64_t);
bool ff_vsq_copy_rpl(uint64_t, uint64_t);
bool ff_vsq_syntax_nal_unit_header(uint64_t, uint64_t, uint64_t);
bool ff_vsq_syntax_profile_tier_level(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vsq_syntax_dpb_parameters(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vsq_syntax_ref_pic_list_struct(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vsq_syntax_general_timing_hrd_parameters(uint64_t, uint64_t);
bool ff_vsq_syntax_ols_timing_hrd_parameters(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vsq_syntax_vui_payload(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vsq_syntax_vui_parameters_default(uint64_t, uint64_t);
bool ff_vsq_syntax_sps_range_extension(uint64_t, uint64_t);
bool ff_vsq_syntax_extension_data(uint64_t, uint64_t);
bool ff_vsq_syntax_rbsp_trailing_bits(uint64_t, uint64_t);
bool vive_vv_sps(uint64_t, uint64_t);
bool vive_sps_id_bits(uint64_t, uint64_t *);
#endif
