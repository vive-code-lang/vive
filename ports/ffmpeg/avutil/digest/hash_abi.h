/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_HASH_H
#define VIVE_AVUTIL_HASH_H
#include "engine_abi.h"

bool ff_vive_hash_record_bind(uint64_t record, uint64_t id, uint64_t family, uint64_t width, uint64_t state);
bool vive_hash_shape(uint64_t id, uint64_t *family, uint64_t *width, uint64_t *offset);
bool vive_hash_open(const uint8_t *name, size_t length, uint64_t size, uint64_t *record, uint64_t *error);
bool vive_hash_drop(uint64_t record, uint64_t family, uint64_t state);
bool vive_digest_start(uint64_t family, uint64_t handle, uint64_t size, uint64_t *checksum);
bool vive_digest_feed(uint64_t family, uint64_t handle, uint64_t checksum,
                      const uint8_t *src, size_t length, uint64_t *next);
bool vive_digest_finish(uint64_t family, uint64_t handle, uint64_t size, uint64_t checksum,
                        uint8_t *dst, size_t length);
bool vive_hash_render(uint64_t family, uint64_t handle, uint64_t size, uint64_t checksum, uint64_t mode,
                      uint8_t *scratch, size_t bytes, uint8_t *dst, size_t capacity,
                      uint8_t *encoded, size_t encoded_capacity, const uint8_t *alphabet, size_t symbols);
#endif
