/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_OPTION_MATCH_H
#define VIVE_FFMPEG_OPTION_MATCH_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ffom_codec_message(uint64_t, uint64_t, uint64_t);
bool ffom_descriptor(uint64_t, uint64_t *);
bool ffom_duplicate(uint64_t, uint64_t);
bool ffom_named(uint64_t, uint64_t *);
bool ffom_test(uint64_t, uint64_t, uint64_t *);
bool ffom_type(uint64_t, uint64_t *);
bool ffom_unsigned(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ffmpeg_find_codec(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result0, uint64_t *result1);
bool vive_ffmpeg_match_option(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_ffmpeg_parse_view(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
bool vive_ffmpeg_vsync_name(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result0, uint64_t *result1);
#endif
