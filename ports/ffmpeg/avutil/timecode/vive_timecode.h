/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_TIMECODE_H
#define VIVE_FFMPEG_TIMECODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_tc_adjust(uint64_t frame, uint64_t fps, uint64_t *adjusted);
bool vive_tc_smpte(uint64_t num, uint64_t den, uint64_t drop, uint64_t hour,
                   uint64_t minute, uint64_t second, uint64_t frame, uint64_t *packed);
bool vive_tc_frame_smpte(uint64_t num, uint64_t den, uint64_t start, uint64_t flags,
                         uint64_t fps, uint64_t frame, uint64_t *packed);
bool vive_tc_decode_smpte(uint64_t num, uint64_t den, uint64_t packed, uint64_t prevent_drop,
                          uint64_t skip_field, uint64_t *drop, uint64_t *hour,
                          uint64_t *minute, uint64_t *second, uint64_t *frame);
bool vive_tc_print_smpte(uint8_t *dst, size_t capacity, uint64_t num, uint64_t den,
                         uint64_t packed, uint64_t prevent_drop, uint64_t skip_field);
bool vive_tc_print_mpeg(uint8_t *dst, size_t capacity, uint64_t packed);
bool vive_tc_print_frame(uint8_t *dst, size_t capacity, uint64_t start, uint64_t flags,
                         uint64_t fps, uint64_t frame);
bool vive_tc_rate(uint64_t num, uint64_t den, uint64_t flags, uint64_t *fps, uint64_t *diagnostic);
bool vive_tc_component_start(uint64_t fps, uint64_t flags, uint64_t hour, uint64_t minute,
                             uint64_t second, uint64_t frame, uint64_t *start);
bool vive_tc_parse(const uint8_t *text, size_t length, uint64_t *flags, uint64_t *hour,
                   uint64_t *minute, uint64_t *second, uint64_t *frame);
#endif
