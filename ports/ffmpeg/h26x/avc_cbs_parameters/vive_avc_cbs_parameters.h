/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CBS_PARAMETERS_H
#define VIVE_AVC_CBS_PARAMETERS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define AVCPS_FIELD(symbol, type, member) \
    bool ff_avcps_field_##symbol(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define AVCPS_ARRAY(symbol, type, member, index) AVCPS_FIELD(symbol, type, member)
#include "avc_parameter_members.inc"
#undef AVCPS_ARRAY
#undef AVCPS_FIELD

bool ff_avcps_header(uint64_t, uint64_t, uint64_t);
bool ff_avcps_trailing(uint64_t);
bool ff_avcps_hrd_object(uint64_t, uint64_t, uint64_t *);
bool ff_avcps_vui_object(uint64_t, uint64_t *);
bool ff_avcps_scaling_object(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_avcps_select_sps(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcps_allocate_map(uint64_t, uint64_t, uint64_t);
bool ff_avcps_more_data(uint64_t, uint64_t, uint64_t *);

bool vive_avcps_sps(uint64_t, uint64_t);
bool vive_avcps_sps_extension(uint64_t, uint64_t);
bool vive_avcps_pps(uint64_t, uint64_t);
bool vive_avcps_default_dpb(uint64_t, uint64_t, uint64_t *);
#endif
