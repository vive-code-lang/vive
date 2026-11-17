/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CBS_SLICE_H
#define VIVE_AVC_CBS_SLICE_H
#include <stdbool.h>
#include <stdint.h>

#define AVCS_FIELD(symbol, member, name, subs) \
    bool ff_avcs_field_##symbol(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#include "avc_slice_members.inc"
#undef AVCS_FIELD

bool ff_avcs_nal_header(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcs_reject(uint64_t, uint64_t, uint64_t);
bool ff_avcs_pps_lookup(uint64_t, uint64_t, uint64_t *);
bool ff_avcs_activate_pps(uint64_t, uint64_t, uint64_t *);
bool ff_avcs_sps_lookup(uint64_t, uint64_t, uint64_t *);
bool ff_avcs_activate_sps(uint64_t, uint64_t);
bool ff_avcs_remember_nal(uint64_t, uint64_t);
bool ff_avcs_frame_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcs_poc_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcs_picture_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcs_pred_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcs_map_fields(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcs_bit_position(uint64_t, uint64_t *);
bool ff_avcs_alignment_one(uint64_t);

bool vive_avcs_cycle_width(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_avcs_slice_header(uint64_t);
#endif
