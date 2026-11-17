/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_TRACKS_H
#define VIVE_MKV_TRACKS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_tracks_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_tracks_und(const uint8_t *, size_t, uint64_t *);
bool vive_mkv_tracks_copy(const uint8_t *, size_t, uint8_t *, size_t);

bool ff_vive_mkv_t_audio(uint64_t, uint64_t *);
bool ff_vive_mkv_t_catalog(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_t_clocks(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_t_copy_extra(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_t_display(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_t_duration(uint64_t, uint64_t);
bool ff_vive_mkv_t_encoding(uint64_t, uint64_t *);
bool ff_vive_mkv_t_extra(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_t_fix_scale(uint64_t);
bool ff_vive_mkv_t_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_t_flags_write(uint64_t, uint64_t);
bool ff_vive_mkv_t_fps(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_t_free_key(uint64_t);
bool ff_vive_mkv_t_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_t_is_webvtt(uint64_t, uint64_t *);
bool ff_vive_mkv_t_log(uint64_t, uint64_t);
bool ff_vive_mkv_t_mappings(uint64_t, uint64_t *);
bool ff_vive_mkv_t_metadata(uint64_t);
bool ff_vive_mkv_t_new(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_t_out_rate(uint64_t, uint64_t);
bool ff_vive_mkv_t_rate(uint64_t, uint64_t);
bool ff_vive_mkv_t_rates(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_t_select(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_t_set_clock(uint64_t, uint64_t);
bool ff_vive_mkv_t_shape(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_t_subtitles(uint64_t, uint64_t *);
bool ff_vive_mkv_t_video(uint64_t, uint64_t *);
#endif
