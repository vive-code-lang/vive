/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_OPTION_FILES_H
#define VIVE_FFMPEG_OPTION_FILES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffmpeg_overwrite(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t *result);
bool vive_ffmpeg_preset_line(const uint8_t *p0, size_t n0, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
bool vive_ffmpeg_preset(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);

bool ffof_apply(uint64_t, uint64_t, uint64_t *);
bool ffof_close(uint64_t);
bool ffof_depth(uint64_t, uint64_t);
bool ffof_exists(uint64_t, uint64_t *);
bool ffof_input(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ffof_next(uint64_t, uint64_t *, uint64_t *);
bool ffof_open(uint64_t, uint64_t *);
bool ffof_path_message(uint64_t, uint64_t, uint64_t);
bool ffof_preset_message(uint64_t, uint64_t);
bool ffof_prompt(uint64_t, uint64_t *);
bool ffof_tty(void);

#endif
