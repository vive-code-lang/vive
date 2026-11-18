/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "engine_abi.h"

/* Each libavutil implementation owns its state type. The checked caller
   selects the algorithm and supplies its digest width to initializers. */
#define FF_VIVE_DIGEST_HOST(algorithm, initialize)                                         \
    bool ff_vive_digest_##algorithm##_new(uint64_t *handle)                                 \
    {                                                                                      \
        *handle = (uintptr_t)av_##algorithm##_alloc();                                     \
        return *handle != 0;                                                               \
    }                                                                                      \
    bool ff_vive_digest_##algorithm##_start(uint64_t handle, uint64_t bits)                \
    {                                                                                      \
        void *ctx = (void *)(uintptr_t)handle;                                              \
        (void)bits;                                                                         \
        initialize;                                                                         \
        return true;                                                                        \
    }                                                                                      \
    bool ff_vive_digest_##algorithm##_update(uint64_t handle, const uint8_t *data, size_t n) \
    {                                                                                      \
        av_##algorithm##_update((void *)(uintptr_t)handle, data, n);                       \
        return true;                                                                        \
    }                                                                                      \
    bool ff_vive_digest_##algorithm##_finish(uint64_t handle, uint8_t *data, size_t n)      \
    {                                                                                      \
        (void)n;                                                                            \
        av_##algorithm##_final((void *)(uintptr_t)handle, data);                            \
        return true;                                                                        \
    }

FF_VIVE_DIGEST_HOST(md5, av_md5_init(ctx))
FF_VIVE_DIGEST_HOST(murmur3, av_murmur3_init(ctx))
FF_VIVE_DIGEST_HOST(ripemd, av_ripemd_init(ctx, bits))
FF_VIVE_DIGEST_HOST(sha, av_sha_init(ctx, bits))
FF_VIVE_DIGEST_HOST(sha512, av_sha512_init(ctx, bits))
#undef FF_VIVE_DIGEST_HOST

bool ff_vive_digest_crc_table(uint64_t *table)
{
    *table = (uintptr_t)av_crc_get_table(AV_CRC_32_IEEE_LE);
    return true;
}

bool ff_vive_digest_crc_update(uint64_t table, uint64_t old, const uint8_t *src, size_t len, uint64_t *next)
{
    *next = av_crc((const AVCRC *)(uintptr_t)table, old, src, len);
    return true;
}

bool ff_vive_digest_adler_update(uint64_t old, const uint8_t *src, size_t len, uint64_t *next)
{
    *next = av_adler32_update(old, src, len);
    return true;
}

bool ff_vive_digest_record_alloc(uint64_t size, uint64_t *record)
{
    *record = (uintptr_t)av_mallocz(size);
    return *record != 0;
}

bool ff_vive_digest_release(uint64_t handle)
{
    av_free((void *)(uintptr_t)handle);
    return true;
}
