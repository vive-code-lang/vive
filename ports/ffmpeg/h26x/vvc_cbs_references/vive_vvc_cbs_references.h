/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CBS_REFERENCES_H
#define VIVE_VVC_CBS_REFERENCES_H
#include <stdbool.h>
#include <stdint.h>
#define VVR_FIELD(name, ...) VVR_##name,
enum VVRField {
#include "vvc_ref_members.inc"
};
#undef VVR_FIELD

bool ff_vvr_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                  uint64_t, uint64_t, uint64_t, uint64_t *);
#define VVR_FIELD(name, ...) \
static inline bool ff_vvr_##name(uint64_t h, uint64_t o, uint64_t i, uint64_t j, uint64_t encoding, \
                                uint64_t width, uint64_t min, uint64_t max, uint64_t *out) \
{ return ff_vvr_field(h, o, VVR_##name, i, j, encoding, width, min, max, out); }
#include "vvc_ref_members.inc"
#undef VVR_FIELD

bool ff_vvr_sequence(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                     uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vvr_video(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vvr_layer_id(uint64_t, uint64_t, uint64_t *);
bool ff_vvr_direct(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vvr_report(uint64_t, uint64_t, uint64_t);
bool ff_vvr_list(uint64_t, uint64_t, uint64_t *);
bool ff_vvr_copy(uint64_t, uint64_t, uint64_t, uint64_t);

bool vive_vvr_bits(uint64_t, uint64_t *);
bool vive_vvr_struct(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvr_lists(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvr_weights(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
