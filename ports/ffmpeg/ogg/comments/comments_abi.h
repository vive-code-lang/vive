/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VORBIS_COMMENT_ABI_H
#define VIVE_FFMPEG_VORBIS_COMMENT_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vorbis_comments_write(uint64_t job, const uint8_t *vendor, size_t n,
                                uint8_t *clock, size_t cap, uint64_t metadata,
                                uint64_t chapters, uint64_t *status);
bool vive_vorbis_comments_length(uint64_t job, const uint8_t *vendor, size_t n,
                                 uint8_t *clock, size_t cap, uint64_t metadata,
                                 uint64_t chapters, uint64_t *status);
bool vive_vorbis_comments_tag(uint64_t job, const uint8_t *prefix, size_t n,
                              const uint8_t *key, size_t k, const uint8_t *value,
                              size_t v, uint64_t *status);
#endif
bool ff_vive_vc_count(uint64_t, uint64_t *);
bool ff_vive_vc_next(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vc_emit(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_vc_chapter(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vc_u32(uint64_t, uint64_t);
bool ff_vive_vc_data(uint64_t, const uint8_t *, size_t);
bool ff_vive_vc_open(uint64_t, uint64_t *);
bool ff_vive_vc_close(uint64_t, uint64_t *);
#endif
