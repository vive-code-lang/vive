/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ALS_BLOCK_EXPORTS_H
#define VIVE_FFMPEG_ALS_BLOCK_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_als_block_sizes(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint8_t *, size_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *);
bool vive_als_rice_word(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_als_block_read(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *);
bool vive_als_restore(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                      const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                      uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_als_channel_group(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, const uint8_t *, size_t,
                            uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t *, uint64_t *);
#endif
bool ff_vive_als_block_diagnostic(uint64_t, uint64_t, uint64_t);
#endif
