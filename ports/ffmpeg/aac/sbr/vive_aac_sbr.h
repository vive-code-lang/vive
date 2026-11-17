/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AAC_SBR_H
#define VIVE_FFMPEG_AAC_SBR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_sbr_header(const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_ps_read(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
