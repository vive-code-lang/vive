/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_TRACK_METADATA_H
#define VIVE_MKV_TRACK_METADATA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_subtitle_classify(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                const uint8_t *, size_t, const uint8_t *, size_t,
                                uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_mapping_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_map_row(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_map_dolby(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_map_report(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
