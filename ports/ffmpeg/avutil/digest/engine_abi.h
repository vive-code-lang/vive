/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_DIGEST_ENGINE_H
#define VIVE_AVUTIL_DIGEST_ENGINE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define FF_VIVE_DIGEST_API(algorithm)                                                   \
    bool ff_vive_digest_##algorithm##_new(uint64_t *handle);                            \
    bool ff_vive_digest_##algorithm##_start(uint64_t handle, uint64_t bits);            \
    bool ff_vive_digest_##algorithm##_update(uint64_t handle, const uint8_t *, size_t); \
    bool ff_vive_digest_##algorithm##_finish(uint64_t handle, uint8_t *, size_t)

FF_VIVE_DIGEST_API(md5);
FF_VIVE_DIGEST_API(murmur3);
FF_VIVE_DIGEST_API(ripemd);
FF_VIVE_DIGEST_API(sha);
FF_VIVE_DIGEST_API(sha512);
#undef FF_VIVE_DIGEST_API
bool ff_vive_digest_crc_table(uint64_t *table);
bool ff_vive_digest_crc_update(uint64_t table, uint64_t old, const uint8_t *, size_t, uint64_t *next);
bool ff_vive_digest_adler_update(uint64_t old, const uint8_t *, size_t, uint64_t *next);
bool ff_vive_digest_record_alloc(uint64_t bytes, uint64_t *record);
bool ff_vive_digest_release(uint64_t handle);
#endif
