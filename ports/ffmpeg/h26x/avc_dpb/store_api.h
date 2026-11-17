/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_DPB_STORE_API_H
#define VIVE_AVC_DPB_STORE_API_H
#include <stdbool.h>
#include <stdint.h>

bool vdps_short_count(uint64_t, uint64_t *);
bool vdps_short_at(uint64_t, uint64_t, uint64_t *);
bool vdps_long_at(uint64_t, uint64_t, uint64_t *);
bool vdps_delayed_at(uint64_t, uint64_t, uint64_t *);
bool vdps_short_put(uint64_t, uint64_t, uint64_t);
bool vdps_set_count(uint64_t, uint64_t);
bool vdps_forget_long(uint64_t, uint64_t, uint64_t);
bool vdps_frame_num(uint64_t, uint64_t *);
bool vdps_ref_mask(uint64_t, uint64_t *);
bool vdps_set_mask(uint64_t, uint64_t);
bool vdps_ec_present(uint64_t);
bool vdps_retain_ec(uint64_t, uint64_t);
bool vdps_reset_defaults(uint64_t);
bool vdps_trace_label(uint64_t, uint64_t);
bool vdps_trace_picture(uint64_t, uint64_t, uint64_t);
bool vdps_trace_match(uint64_t, uint64_t, uint64_t);
bool vdps_trace_remove(uint64_t, uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_pic_num(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_avc_dpb_print(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_dpb_find(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_avc_dpb_remove_at(uint64_t, uint64_t);
bool vive_avc_dpb_remove_short(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_dpb_remove_long(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_dpb_clear(uint64_t);
#endif
#endif
