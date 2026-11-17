/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_FLAC_PRIVATE_H
#define VIVE_MKV_FLAC_PRIVATE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_flac_read(uint64_t, const uint8_t *, size_t);
bool vive_mkv_flac_mask(const uint8_t *, size_t, uint64_t *);

bool ff_vive_mkv_flac_comments(uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_mkv_flac_layout(uint64_t, uint64_t);
bool ff_vive_mkv_flac_log(uint64_t, uint64_t);
bool ff_vive_mkv_flac_streaminfo(uint64_t, uint64_t, uint64_t);
#endif
