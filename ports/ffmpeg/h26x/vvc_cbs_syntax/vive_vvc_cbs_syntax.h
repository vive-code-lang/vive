/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CBS_SYNTAX_H
#define VIVE_VVC_CBS_SYNTAX_H
#include <stdbool.h>
#include <stdint.h>

#define VVS_MEMBER(name, ...) VVS_##name,
#define VVS_ARRAY VVS_MEMBER
enum VVSMemberID {
#include "vvc_syntax_members.inc"
};
#undef VVS_MEMBER
bool ff_vvcsyn_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define VVS_MEMBER(name, ...) \
static inline bool ff_vvcsyn_##name(uint64_t job, uint64_t object, uint64_t index, uint64_t encoding, \
    uint64_t width, uint64_t low, uint64_t high, uint64_t *value) \
{ return ff_vvcsyn_field(job, object, VVS_##name, index, encoding, width, low, high, value); }
#include "vvc_syntax_members.inc"
#undef VVS_MEMBER
#undef VVS_ARRAY

bool ff_vvcsyn_literal(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vvcsyn_cursor(uint64_t, uint64_t *);
bool ff_vvcsyn_heading(uint64_t, uint64_t);
bool ff_vvcsyn_gci(uint64_t, uint64_t *);
bool ff_vvcsyn_profile(uint64_t, uint64_t, uint64_t *);
bool ff_vvcsyn_extension(uint64_t, uint64_t, uint64_t *);
bool ff_vvcsyn_picture(uint64_t, uint64_t);
bool ff_vvcsyn_messages(uint64_t, uint64_t, uint64_t);
bool ff_vvcsyn_bit_count(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vvcsyn_more(uint64_t, uint64_t *);
bool ff_vvcsyn_skip(uint64_t);
bool ff_vvcsyn_set_length(uint64_t, uint64_t);
bool ff_vvcsyn_restore(uint64_t);
bool ff_vvcsyn_allocate(uint64_t, uint64_t, uint64_t);
bool ff_vvcsyn_byte(uint64_t, uint64_t, uint64_t *);
bool ff_vvcsyn_merge_byte(uint64_t, uint64_t, uint64_t);

bool vive_vvcsyn_padding(uint64_t, uint64_t *);
bool vive_vvcsyn_alignment(uint64_t, uint64_t);
bool vive_vvcsyn_header(uint64_t, uint64_t, uint64_t);
bool vive_vvcsyn_constraints(uint64_t, uint64_t);
bool vive_vvcsyn_tier(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvcsyn_aux(uint64_t, uint64_t, uint64_t);
bool vive_vvcsyn_ext(uint64_t, uint64_t);
#endif
