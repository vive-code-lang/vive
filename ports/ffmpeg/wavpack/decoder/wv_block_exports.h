/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_BLOCK_EXPORTS_H
#define VIVE_WV_BLOCK_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_wv_block_header(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                             uint64_t *);
bool vive_wv_block_mode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                             uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                             uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_wv_block_rate(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_wv_block_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                             uint64_t *, uint64_t *);
bool vive_wv_custom_rate(const uint8_t *, size_t, uint64_t, uint64_t *);
#endif
#endif
