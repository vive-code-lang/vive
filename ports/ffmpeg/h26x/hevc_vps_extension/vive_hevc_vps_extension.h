/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_VPS_EXTENSION_H
#define VIVE_HEVC_VPS_EXTENSION_H
#include <stdbool.h>
#include <stdint.h>

bool vive_hevc_vps_extension(uint64_t job, uint64_t included, uint64_t *status);
bool ff_vive_vx_inputs(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vx_bits(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vx_ue(uint64_t, uint64_t *);
bool ff_vive_vx_ue31(uint64_t, uint64_t *);
bool ff_vive_vx_ue_long(uint64_t, uint64_t *);
bool ff_vive_vx_align(uint64_t);
bool ff_vive_vx_skip(uint64_t, uint64_t);
bool ff_vive_vx_profile(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vx_notice(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vx_layer_count(uint64_t, uint64_t);
bool ff_vive_vx_scalability(uint64_t, uint64_t);
bool ff_vive_vx_map_layer(uint64_t, uint64_t);
bool ff_vive_vx_view_id(uint64_t, uint64_t, uint64_t);
bool ff_vive_vx_direct_ref(uint64_t, uint64_t);
bool ff_vive_vx_extra_sets(uint64_t, uint64_t);
bool ff_vive_vx_output_sets(uint64_t, uint64_t);
bool ff_vive_vx_ref_layers_active(uint64_t, uint64_t);
bool ff_vive_vx_output_layers(uint64_t, uint64_t);
bool ff_vive_vx_geometry(uint64_t, uint64_t, uint64_t);
bool ff_vive_vx_chroma(uint64_t, uint64_t);
bool ff_vive_vx_separate_plane(uint64_t, uint64_t);
bool ff_vive_vx_depth(uint64_t, uint64_t, uint64_t);
bool ff_vive_vx_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vx_prediction(uint64_t, uint64_t, uint64_t);
bool ff_vive_vx_no_poc(uint64_t, uint64_t);
bool ff_vive_vx_dpb(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
