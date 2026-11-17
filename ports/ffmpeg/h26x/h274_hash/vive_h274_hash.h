/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H274_HASH_H
#define VIVE_H274_HASH_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_h274_plane_md5(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t first, uint64_t stride, uint64_t width, uint64_t height, uint64_t shift, uint64_t big, uint64_t *matched);
bool vive_h274_plane_crc(const uint8_t *, size_t, uint8_t *, size_t, uint64_t first, uint64_t stride, uint64_t width, uint64_t height, uint64_t shift, uint64_t big, uint64_t *result);
bool vive_h274_plane_sum(const uint8_t *, size_t, uint64_t first, uint64_t stride, uint64_t width, uint64_t height, uint64_t shift, uint64_t *result);
bool vive_h274_hash_init(uint64_t job, uint64_t valid, uint64_t requested, uint64_t invalid, uint64_t nomem, uint64_t *status);
bool vive_h274_hash_close(uint64_t job);
bool vive_h274_hash_verify(uint64_t job, uint64_t valid, uint64_t width, uint64_t height, uint64_t big, uint64_t invalid, uint64_t mismatch, uint64_t nomem, uint64_t *status);

bool ff_vive_h274_hash_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_h274_hash_alloc(uint64_t, uint64_t *);
bool ff_vive_h274_hash_type(uint64_t, uint64_t);
bool ff_vive_h274_hash_alloc_digest(uint64_t, uint64_t *);
bool ff_vive_h274_hash_drop(uint64_t);
bool ff_vive_h274_hash_drop_digest(uint64_t);
bool ff_vive_h274_hash_drop_scratch(uint64_t);
bool ff_vive_h274_hash_types(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_h274_hash_format(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_h274_hash_shift(uint64_t, uint64_t, uint64_t *);
bool ff_vive_h274_hash_reserve(uint64_t, uint64_t *);
bool ff_vive_h274_hash_md5(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_h274_hash_crc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_h274_hash_sum(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
