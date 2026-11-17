/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_OPTION_VALUES_H
#define VIVE_FFMPEG_OPTION_VALUES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffmpeg_alias(uint64_t x0, uint64_t x1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t *result);
bool vive_ffmpeg_option_text(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_ffmpeg_option_stream_id(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_ffmpeg_option_time(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_ffmpeg_progress(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t *result);
bool vive_ffmpeg_default_option(uint64_t x0, uint64_t *result);
bool vive_ffmpeg_vstats_filename(uint64_t x0, uint64_t *result);

bool ffov_date(uint64_t, uint64_t, uint64_t *);
bool ffov_default(uint64_t, uint64_t *);
bool ffov_dynamic(uint64_t, uint64_t *);
bool ffov_free(uint64_t);
bool ffov_grow(uint64_t, uint64_t, uint64_t *);
bool ffov_id_error(uint64_t);
bool ffov_named(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool ffov_open_progress(uint64_t, uint64_t, uint64_t *);
bool ffov_original(uint64_t, uint64_t *);
bool ffov_period(uint64_t, uint64_t);
bool ffov_prepare(uint64_t, uint64_t, uint64_t *);
bool ffov_progress_error(uint64_t, uint64_t, uint64_t);
bool ffov_publish(uint64_t, uint64_t);
bool ffov_restore_dict(uint64_t, uint64_t);
bool ffov_save_dict(uint64_t, uint64_t);
bool ffov_save_filename(uint64_t);
bool ffov_save_progress(uint64_t);
bool ffov_set_date(uint64_t);
bool ffov_stage_text(uint64_t, uint64_t, uint64_t *);
bool ffov_stats_filename(uint64_t, uint64_t *);
bool ffov_stream_id(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffov_time(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ffov_warning(uint64_t, uint64_t);

#endif
