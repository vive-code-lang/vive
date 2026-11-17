/* SPDX-License-Identifier: MIT */
#ifndef VIVE_VORBIS_COMMENT_READ_H
#define VIVE_VORBIS_COMMENT_READ_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_vorbis_comments_header(const uint8_t *, size_t, uint64_t *result0, uint64_t *result1);
bool vive_vorbis_comments_read(uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_vorbis_comments_stream(uint64_t, uint8_t *, size_t, uint64_t *);

bool ff_vive_vcr_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcr_append(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t);
bool ff_vive_vcr_b64(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool ff_vive_vcr_chapter(uint64_t, uint64_t, uint64_t);
bool ff_vive_vcr_chapters(uint64_t, uint64_t *);
bool ff_vive_vcr_convert(uint64_t);
bool ff_vive_vcr_event(uint64_t);
bool ff_vive_vcr_exists(uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_vcr_free(uint64_t);
bool ff_vive_vcr_id(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcr_left(uint64_t, uint64_t);
bool ff_vive_vcr_missing(uint64_t, uint64_t);
bool ff_vive_vcr_picture(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcr_picture_log(uint64_t, uint64_t);
bool ff_vive_vcr_separate(uint64_t, const uint8_t *, size_t);
bool ff_vive_vcr_title(uint64_t, uint64_t, const uint8_t *, size_t);
#endif
