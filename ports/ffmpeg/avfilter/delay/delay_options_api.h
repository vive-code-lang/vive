/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ADELAY_OPTIONS_H
#define VIVE_FFMPEG_ADELAY_OPTIONS_H

#include <stdbool.h>
#include <stdint.h>

bool vad_opt_next(uint64_t, uint64_t *);
bool vad_opt_integer(uint64_t, uint64_t *, uint64_t *);
bool vad_opt_float(uint64_t, uint64_t *);
bool vad_opt_signed(uint64_t, uint64_t *);
bool vad_opt_report(uint64_t, uint64_t);
bool vad_opt_prepare(uint64_t);
bool vad_opt_duplicate(uint64_t, uint64_t);
bool vad_opt_read(uint64_t, uint64_t, uint64_t *);
bool vad_opt_write(uint64_t, uint64_t, uint64_t);
bool vad_opt_padding(uint64_t, uint64_t);
bool vad_opt_allocate(uint64_t, uint64_t, uint64_t);
bool vad_opt_clear(uint64_t, uint64_t);
bool vad_opt_resize(uint64_t, uint64_t, uint64_t, uint64_t *);

bool vive_adelay_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_adelay_command(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
