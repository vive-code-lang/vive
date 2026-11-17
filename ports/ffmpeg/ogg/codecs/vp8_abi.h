/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_VP8_H
#define VIVE_OGG_VP8_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ogg_vp8_header(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_vp8_granule(uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_vp8_packet(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_vp8_anchor(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
