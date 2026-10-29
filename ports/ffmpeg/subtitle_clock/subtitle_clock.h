/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SUBTITLE_CLOCK_H
#define VIVE_SUBTITLE_CLOCK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_realtext_chunk(const uint8_t *text, size_t n, uint64_t *kind);
bool vive_realtext_header(uint64_t job, const uint8_t *default_text, size_t n, uint64_t max,
                          uint64_t invalid, uint64_t nomem, uint64_t *result);
bool vive_realtext_clock(const uint8_t *src, size_t n, uint64_t unsigned_max, uint64_t *stamp, uint64_t *effect);
bool vive_realtext_detect(const uint8_t *src, size_t n, const uint8_t *pattern, size_t width, uint64_t *score);
bool vive_subviewer_line(const uint8_t *text, size_t n, const uint8_t *tags, size_t ntags, uint64_t max,
                         uint64_t *count, uint64_t *kind, uint64_t *pts, uint64_t *span, uint64_t *effect);
bool vive_subviewer_metadata(const uint8_t *text, size_t n, uint8_t *key, size_t nk, uint8_t *value, size_t nv);
bool vive_subviewer_header(uint64_t job, uint64_t invalid, uint64_t nomem, uint64_t *result);
bool vive_subviewer_event_clock(const uint8_t *src, size_t n, uint64_t unsigned_max, uint64_t *pts, uint64_t *duration, uint64_t *matched, uint64_t *effect);
bool vive_subviewer_detect(const uint8_t *src, size_t n, const uint8_t *pattern, size_t width, uint64_t unsigned_max, uint64_t *score, uint64_t *effect);
#endif
bool ff_vive_rt_stream(uint64_t job, uint64_t *made);
bool ff_vive_rt_scan_state(uint64_t effect);
bool ff_vive_rt_reader(uint64_t job);
bool ff_vive_rt_begin(uint64_t job, uint64_t ticks);
bool ff_vive_rt_chunk(uint64_t job, uint64_t *length, uint64_t *kind);
bool ff_vive_rt_has_header(uint64_t job, uint64_t *found);
bool ff_vive_rt_clock(uint64_t job, uint64_t field, uint64_t *found, uint64_t *value);
bool ff_vive_rt_save_header(uint64_t job);
bool ff_vive_rt_insert(uint64_t job, uint64_t merge);
bool ff_vive_rt_stamp(uint64_t job, uint64_t pts, uint64_t duration);
bool ff_vive_rt_clear(uint64_t job);
bool ff_vive_rt_finalize(uint64_t job);
bool ff_vive_rt_free(uint64_t job);
bool ff_vive_sv_stream(uint64_t job);
bool ff_vive_sv_seekback(uint64_t job, uint64_t size, uint64_t *answer);
bool ff_vive_sv_prefix(uint64_t job, uint64_t *tag);
bool ff_vive_sv_rewind(uint64_t job);
bool ff_vive_sv_begin(uint64_t job, uint64_t ticks);
bool ff_vive_sv_line(uint64_t job, uint64_t *raw, uint64_t *kind, uint64_t *pts, uint64_t *duration);
bool ff_vive_sv_stored(uint64_t job, uint64_t *found);
bool ff_vive_sv_append(uint64_t job);
bool ff_vive_sv_extradata(uint64_t job, uint64_t *status);
bool ff_vive_sv_metadata(uint64_t job);
bool ff_vive_sv_tell(uint64_t job);
bool ff_vive_sv_insert(uint64_t job, uint64_t newline, uint64_t merge);
bool ff_vive_sv_stamp(uint64_t job, uint64_t pos, uint64_t pts, uint64_t duration);
bool ff_vive_sv_finalize(uint64_t job);
bool ff_vive_sv_free(uint64_t job);
#endif
