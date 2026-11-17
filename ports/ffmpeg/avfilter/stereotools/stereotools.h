/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_STEREOTOOLS_H
#define VIVE_FFMPEG_STEREOTOOLS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vst_atan(uint64_t, uint64_t *);
bool ff_vst_sincos(uint64_t, uint64_t *, uint64_t *);
bool ff_vst_option(uint64_t, uint64_t *);
bool ff_vst_configure(uint64_t, uint64_t *);

bool vive_stereotools_ring(uint64_t, uint64_t *);
bool vive_stereotools_plan(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_stereotools_process(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_stereotools_command(uint64_t, uint64_t *);
#endif
