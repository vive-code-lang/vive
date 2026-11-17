/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PS_TABLES_FIXED_H
#define VIVE_FFMPEG_PS_TABLES_FIXED_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_ps_tables_fixed_smooth(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
bool vive_aac_ps_tables_fixed_mix(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_aac_ps_tables_fixed_delays(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_aac_ps_tables_fixed_filter(uint8_t *, size_t, uint64_t, uint64_t);
#endif
