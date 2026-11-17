/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ID3_H
#define VIVE_ID3_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_id3_header_match(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_id3_header_length(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_id3v1_read(uint64_t, uint64_t, uint64_t, uint8_t *, size_t);
bool ff_vive_id3v1_tell(uint64_t, uint64_t *);
bool ff_vive_id3v1_size(uint64_t, uint64_t *);
bool ff_vive_id3v1_seek(uint64_t, uint64_t);
bool ff_vive_id3v1_bytes(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_id3v1_text(uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t);
bool ff_vive_id3v1_track(uint64_t, uint64_t);
bool ff_vive_id3v1_genre(uint64_t, uint64_t);
#endif
