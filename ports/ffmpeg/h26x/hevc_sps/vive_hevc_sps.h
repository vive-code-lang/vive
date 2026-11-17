/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_SPS_H
#define VIVE_HEVC_SPS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_vui(const uint8_t *src, size_t size, uint64_t job, uint64_t chroma,
                   uint64_t apply, uint64_t ignore_crop, uint64_t end, uint64_t limit, uint64_t *next);
bool vive_hevc_forget_vps(uint64_t store, uint64_t id);
bool vive_hevc_uninit_sets(uint64_t store, uint64_t videos, uint64_t sequences, uint64_t pictures);
bool vive_hevc_decode_sequence(uint64_t job, uint64_t store, uint64_t oom, uint64_t debug, uint64_t *result);
bool vive_hevc_parse_sps(const uint8_t *src, size_t size, uint64_t job, uint64_t start,
                         uint64_t end, uint64_t limit, uint64_t invalid, uint64_t layer,
                         uint64_t apply, uint64_t ignore_crop, uint64_t explode);
bool vive_hevc_sps_same_data(const uint8_t *left, size_t left_size, const uint8_t *right,
                             size_t right_size, uint64_t *equal);
#endif

bool ff_vive_sets_allocate(uint64_t, uint64_t *);
bool ff_vive_sets_announce(uint64_t);
bool ff_vive_sets_discard(uint64_t);
bool ff_vive_sets_drop_picture(uint64_t, uint64_t);
bool ff_vive_sets_drop_sequence(uint64_t, uint64_t);
bool ff_vive_sets_drop_video(uint64_t, uint64_t);
bool ff_vive_sets_equal(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sets_install(uint64_t, uint64_t);
bool ff_vive_sets_parse(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sets_parsed(uint64_t, uint64_t);
bool ff_vive_sets_picture(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sets_sequence(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sets_snapshot(uint64_t, uint64_t *);
bool ff_vive_sets_video(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sps_at(uint64_t, uint64_t);
bool ff_vive_sps_blocks(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sps_ctbs(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sps_defaults(uint64_t);
bool ff_vive_sps_error_kind(uint64_t, uint64_t, uint64_t);
bool ff_vive_sps_id(uint64_t, uint64_t *);
bool ff_vive_sps_image(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sps_layer(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sps_long_ref(uint64_t, uint64_t, uint64_t);
bool ff_vive_sps_map(uint64_t, uint64_t);
bool ff_vive_sps_notice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sps_palette(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sps_pcm(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sps_ptl(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sps_rep(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sps_rep_window(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sps_retain(uint64_t, uint64_t);
bool ff_vive_sps_rps(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sps_sar(uint64_t);
bool ff_vive_sps_scaling(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sps_set_id(uint64_t, uint64_t);
bool ff_vive_sps_set_layer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sps_set_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sps_slot(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sps_vps_dpb(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sps_vps_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sps_vui(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sps_window(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vui_common(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vui_display(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vui_format(uint64_t, uint64_t *);
bool ff_vive_vui_hrd(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vui_hrd_flag(uint64_t, uint64_t);
bool ff_vive_vui_log(uint64_t, uint64_t);
bool ff_vive_vui_picture_flags(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vui_prop_flag(uint64_t, uint64_t);
bool ff_vive_vui_rate(uint64_t, uint64_t, uint64_t);
bool ff_vive_vui_restore(uint64_t);
bool ff_vive_vui_restrict_flag(uint64_t, uint64_t);
bool ff_vive_vui_restrictions(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vui_save(uint64_t);
bool ff_vive_vui_set_format(uint64_t, uint64_t);
bool ff_vive_vui_ticks(uint64_t, uint64_t);
bool ff_vive_vui_timing_flag(uint64_t, uint64_t);
bool ff_vive_vui_window_flag(uint64_t, uint64_t);
#define SPS_PUT(name) bool ff_vive_sps_put_##name(uint64_t job, uint64_t value);
#define SPS_GET(name) bool ff_vive_sps_get_##name(uint64_t job, uint64_t *value);
#include "sps_fields.inc"
#undef SPS_GET
#undef SPS_PUT
#endif
