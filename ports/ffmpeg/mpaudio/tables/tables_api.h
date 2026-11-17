/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_TABLES_API_H
#define VIVE_MPA_TABLES_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mpa_table_small(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_mpa_table_escape(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_mpa_table_intensity(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_mpa_table_common(const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t);
bool ff_vive_mpa_vlc_pair(uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_mpa_vlc_quad(uint64_t, uint64_t, uint64_t);
#endif
