/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_CBS_SEI_H
#define VIVE_HEVC_CBS_SEI_H
#include <stdbool.h>
#include <stdint.h>

#define HSEI_MEMBER_TYPE(name) bool ff_hsei_field_##name(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *)
#define HS0(type, name) HSEI_MEMBER_TYPE(name);
#define HS1(type, name, a) HS0(type, name)
#define HS2(type, name, a, b) HS0(type, name)
#define HS3(type, name, a, b, c) HS0(type, name)
#include "hevc_cbs_sei_members.inc"
#undef HS0
#undef HS1
#undef HS2
#undef HS3
#undef HSEI_MEMBER_TYPE

bool ff_hsei_active_sps(uint64_t, uint64_t *);
bool ff_hsei_select_sps(uint64_t, uint64_t, uint64_t *);
bool ff_hsei_select_vps(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_hsei_reference_sps(uint64_t, uint64_t);
bool ff_hsei_hrd_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_hsei_hrd_lengths(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_hsei_hrd_detail(uint64_t, uint64_t *, uint64_t *);
bool ff_hsei_scan_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_hsei_colour(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_hsei_chroma(uint64_t, uint64_t *);
bool ff_hsei_extension(uint64_t, uint64_t, uint64_t *);
bool ff_hsei_mark_extension(uint64_t);
bool ff_hsei_error(uint64_t, uint64_t, uint64_t);

#define HS_ARGS_0 uint64_t
#define HS_ARGS_1 uint64_t, uint64_t
#define HS_ARGS_2 uint64_t, uint64_t
#define HS_PAYLOAD(fn, type, name, symbol, state) bool vive_hsei_##symbol(HS_ARGS_##state);
#include "hevc_cbs_sei_payloads.inc"
#undef HS_PAYLOAD
#undef HS_ARGS_0
#undef HS_ARGS_2
#undef HS_ARGS_1
bool vive_hsei_mantissa_bits(uint64_t, uint64_t, uint64_t *);
#endif
