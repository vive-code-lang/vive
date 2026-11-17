/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ASTATS_REPORT_H
#define VIVE_FFMPEG_ASTATS_REPORT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vasts_heading(uint64_t, uint64_t);
bool vasts_meta(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t);
bool vasts_number(uint64_t, const uint8_t *, size_t, uint64_t);
bool vasts_integer(uint64_t, const uint8_t *, size_t, uint64_t);
bool vasts_depth(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_astats_report(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
