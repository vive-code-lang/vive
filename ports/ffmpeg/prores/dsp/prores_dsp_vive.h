/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_DSP_H
#define VIVE_PRORES_DSP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_prores_dsp_window(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_prores_dsp_transform(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_prores_dsp_write(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t);
bool vive_prores_dsp_write_alias(uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t);
#endif
#endif
