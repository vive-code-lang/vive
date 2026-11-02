/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HASHENC_H
#define VIVE_FFMPEG_HASHENC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_framehash_record(uint8_t *, size_t, uint64_t stream, uint64_t dts, uint64_t pts,
                           uint64_t duration, uint64_t size, uint64_t *written);
bool vive_hashenc_slot(uint64_t separate, uint64_t streams, uint64_t index, uint64_t size,
                       uint64_t available, uint64_t *slot);
bool vive_hashenc_trailer(const uint8_t *, size_t, uint8_t *, size_t, uint64_t separate,
                          uint64_t index, uint64_t media, uint64_t *written);
bool vive_hashenc_hex(const uint8_t *, size_t, uint8_t *, size_t, uint64_t newline,
                      uint64_t *written);
bool vive_framehash_header_tag(uint64_t streams, uint64_t exact, uint64_t media, uint64_t ordinal,
                              uint64_t *tag);
bool vive_framehash_header_line(const uint8_t *, size_t, uint8_t *, size_t, uint64_t tag,
                               uint64_t index, uint64_t first, uint64_t second, uint64_t *written);
#endif
#endif
