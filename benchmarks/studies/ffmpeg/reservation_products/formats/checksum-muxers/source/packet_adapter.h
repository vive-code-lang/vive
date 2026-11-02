/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "span_adapter.h"

static inline int ff_vive_hash_hex(struct AVHashContext *hash, char *dst, size_t capacity,
                                   int newline)
{
    uint8_t digest[AV_HASH_MAX_SIZE];
    uint64_t written;
    av_hash_final(hash, digest);
    return vive_hashenc_hex(digest, av_hash_get_size(hash), (uint8_t *)dst, capacity,
                            newline, &written) ? (int)written : AVERROR_BUG;
}

static inline int ff_vive_write_framehash_hex(AVIOContext *pb, struct AVHashContext *hash,
                                              char *buf, size_t capacity, size_t prefix)
{
    int bytes = ff_vive_hash_hex(hash, buf + prefix, capacity - prefix, 0);
    if (bytes < 0)
        return bytes;
    avio_write(pb, (const uint8_t *)buf, prefix + bytes);
    return 0;
}
