/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_THEORA_H
#define VIVE_OGG_THEORA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ogg_theora_header(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_theora_ident(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_theora_extra_size(uint64_t, uint64_t, uint64_t *);
bool vive_ogg_theora_extra(uint8_t *, size_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool vive_ogg_theora_granule(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_theora_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_theora_anchor(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
