/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "ripemd_vive.h"

int av_ripemd_init(AVRIPEMD *ctx, int bits)
{
    uint64_t width, accepted;
    av_assert0(vive_ripe_init((uint8_t *)ctx->state, sizeof(ctx->state), bits, &width, &accepted));
    ctx->digest_len = width;
    if (!accepted)
        return AVERROR(EINVAL);
    ctx->mode = width;
    ctx->count = 0;
    return 0;
}

void av_ripemd_update(AVRIPEMD *ctx, const uint8_t *data, size_t len)
{
    av_assert0(vive_ripe_absorb((uint8_t *)ctx->state, sizeof(ctx->state),
                               ctx->buffer, sizeof(ctx->buffer), data, len,
                               ctx->mode, ctx->count, &ctx->count));
}

void av_ripemd_final(AVRIPEMD *ctx, uint8_t *digest)
{
    av_assert0(vive_ripe_final((uint8_t *)ctx->state, sizeof(ctx->state),
                              ctx->buffer, sizeof(ctx->buffer), digest, ctx->digest_len * 4,
                              ctx->mode, ctx->digest_len, ctx->count, &ctx->count));
}
