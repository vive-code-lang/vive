/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_DPB_REORDER_API_H
#define VIVE_AVC_DPB_REORDER_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vdpr_history(uint64_t);
bool vdpr_initial_lists(uint64_t, uint64_t);
bool vdpr_field_lists(uint64_t);
bool vdpr_list_size(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdpr_edit_code(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdpr_slot(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdpr_fallback(uint64_t, uint64_t, uint64_t *);
bool vdpr_origin(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vdpr_attributes(uint64_t, uint64_t *, uint64_t *);
bool vdpr_compatible(uint64_t, uint64_t);
bool vdpr_empty(uint64_t);
bool vdpr_copy(uint64_t, uint64_t);
bool vdpr_assign(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdpr_live(uint64_t);
bool vdpr_notice(uint64_t, uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_reorder(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t *);
#endif
#endif
