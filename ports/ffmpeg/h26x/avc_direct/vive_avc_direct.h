/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_DIRECT_H
#define VIVE_FFMPEG_AVC_DIRECT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_direct_distances(uint64_t, uint64_t, uint64_t);
bool vive_avc_direct_lists(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_direct_scale(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_avc_direct_motion(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
bool vv_avd_refs(uint64_t, uint64_t, uint64_t *);
bool vv_avd_ref_poc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vv_avd_ref_long(uint64_t, uint64_t, uint64_t *);
bool vv_avd_current_poc(uint64_t, uint64_t, uint64_t *);
bool vv_avd_col_poc(uint64_t, uint64_t, uint64_t *);
bool vv_avd_put_scale(uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_avd_report(uint64_t, uint64_t);
bool vv_avd_ref_key(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vv_avd_ref_bits(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vv_avd_current_count(uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_avd_current_key(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_avd_mirror_field(uint64_t);
bool vv_avd_set_mbaff(uint64_t, uint64_t);
bool vv_avd_check_mbaff(uint64_t, uint64_t);
bool vv_avd_col_mbaff(uint64_t, uint64_t *);
bool vv_avd_col_count(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vv_avd_col_key(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vv_avd_parity(uint64_t, uint64_t);
bool vv_avd_fieldoff(uint64_t, uint64_t);
bool vv_avd_zero_map(uint64_t, uint64_t, uint64_t);
bool vv_avd_map_at(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_avd_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vv_avd_wait_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vv_avd_wait(uint64_t, uint64_t, uint64_t);
bool vv_avd_macroblock(uint64_t, uint64_t, uint64_t *);
bool vv_avd_col_ref(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vv_avd_col_mv(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vv_avd_col_info(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vv_avd_map_load(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vv_avd_scale_load(uint64_t, uint64_t, uint64_t, uint64_t *);

#endif
