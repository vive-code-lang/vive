/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_FIELD_H
#define VIVE_FFMPEG_AVC_FIELD_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_field_start(uint64_t, uint64_t, uint64_t *);
bool vive_avc_field_fill(uint8_t *, size_t);
bool vive_avc_field_copy(const uint8_t *, size_t, uint8_t *, size_t);
#endif
bool vvaf_parameters(uint64_t, uint64_t, uint64_t *);
bool vvaf_inputs(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
    uint64_t *, uint64_t *, uint64_t *);
bool vvaf_reorder(uint64_t, uint64_t);
bool vvaf_mode(uint64_t, uint64_t, uint64_t);
bool vvaf_is_field(uint64_t, uint64_t *);
bool vvaf_slice_poc(uint64_t);
bool vvaf_offset(uint64_t, uint64_t);
bool vvaf_frames(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvaf_previous(uint64_t, uint64_t);
bool vvaf_current_field(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvaf_progress(uint64_t, uint64_t);
bool vvaf_mode_error(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vvaf_first(uint64_t, uint64_t);
bool vvaf_short(uint64_t, uint64_t *);
bool vvaf_gap_notice(uint64_t, uint64_t, uint64_t);
bool vvaf_history_count(uint64_t, uint64_t *);
bool vvaf_history_at(uint64_t, uint64_t, uint64_t);
bool vvaf_new_picture(uint64_t, uint64_t *);
bool vvaf_gap_picture(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vvaf_marking(uint64_t, uint64_t *);
bool vvaf_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvaf_await(uint64_t, uint64_t);
bool vvaf_share_picture(uint64_t, uint64_t, uint64_t *);
bool vvaf_poc_gray(uint64_t, uint64_t, uint64_t);
bool vvaf_conceal_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvaf_color(uint64_t, uint64_t, uint64_t);
bool vvaf_gray(uint64_t);
bool vvaf_number(uint64_t, uint64_t);
bool vvaf_pair_status(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vvaf_missing(uint64_t, uint64_t);
bool vvaf_drop_current(uint64_t);
bool vvaf_continue(uint64_t, uint64_t);
bool vvaf_map_inputs(uint64_t, uint64_t *, uint64_t *);
bool vvaf_clear_map(uint64_t, uint64_t, uint64_t);
bool vvaf_finish_poc(uint64_t, uint64_t *);
bool vvaf_commit_marking(uint64_t, uint64_t);
bool vvaf_recovery_in(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
    uint64_t *);
bool vvaf_recovery(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vvaf_export(uint64_t, uint64_t *);
bool vvaf_select(uint64_t, uint64_t *);
#endif
