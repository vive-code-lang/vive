/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sha.h>
#include <string.h>

av_cold int SHA_API(init)(SHA_CTX *ctx, int bits)
{
    return vive_ff_sha_start((uint8_t *)ctx, sizeof(*ctx), bits, SHA_WIDE) ? 0 : AVERROR(EINVAL);
}

void SHA_API(update)(SHA_CTX *ctx, const uint8_t *data, size_t len)
{
    vive_ff_sha_feed((uint8_t *)ctx, sizeof(*ctx), data, len, SHA_WIDE);
}

void SHA_API(final)(SHA_CTX *ctx, uint8_t *dst)
{
    uint8_t sum[64];
    uint64_t size;
    if (vive_ff_sha_finish((uint8_t *)ctx, sizeof(*ctx), sum, sizeof(sum), SHA_WIDE, &size))
        memcpy(dst, sum, size);
}
