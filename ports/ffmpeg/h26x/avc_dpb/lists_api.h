/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_DPB_LISTS_API_H
#define VIVE_FFMPEG_AVC_DPB_LISTS_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vdpl_picture(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdpl_properties(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vdpl_field_poc(uint64_t, uint64_t, uint64_t *);
bool vdpl_frame_stride(uint64_t, uint64_t, uint64_t *);
bool vdpl_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vdpl_storage(uint64_t, uint64_t *);
bool vdpl_number(uint64_t, uint64_t);
bool vdpl_entry(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdpl_default(uint64_t, uint64_t, uint64_t *);
bool vdpl_parent(uint64_t, uint64_t *);
bool vdpl_project(uint64_t, uint64_t);
bool vdpl_copy(uint64_t, uint64_t);
bool vdpl_swap(uint64_t, uint64_t);
bool vdpl_zero(uint64_t, uint64_t);
bool vdpl_stride(uint64_t, uint64_t, uint64_t *);
bool vdpl_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdpl_field(uint64_t, uint64_t, uint64_t);
bool vdpl_ref_id(uint64_t, uint64_t);
bool vdpl_discard(uint64_t);
bool vdpl_trace(uint64_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_dpb_field(uint64_t, uint64_t);
bool vive_avc_dpb_mismatch(uint64_t, uint64_t, uint64_t *);
bool vive_avc_dpb_initial_lists(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t);
bool vive_avc_dpb_mbaff_lists(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
