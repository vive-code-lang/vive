/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_VORBIS_H
#define VIVE_OGG_VORBIS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ogg_vorbis_ident(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                           uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_vorbis_header(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_vorbis_comment_trim(uint8_t *, size_t, uint64_t *);
bool vive_ogg_vorbis_modes(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_vorbis_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_vorbis_anchor(const uint8_t *, size_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                            uint64_t *, uint64_t *);
bool vive_ogg_vorbis_final(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_vorbis_extra_size(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_vorbis_extra(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint64_t, uint64_t *);
#endif

#endif
