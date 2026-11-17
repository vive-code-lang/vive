/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "murmur_vive.h"

typedef struct AVMurMur3 {
    uint8_t bytes[48];
} AVMurMur3;

AVMurMur3 *av_murmur3_alloc(void)
{
    return av_mallocz(sizeof(AVMurMur3));
}

void av_murmur3_init_seeded(AVMurMur3 *ctx, uint64_t seed)
{
    av_assert0(vive_murmur_seed(ctx->bytes, sizeof(ctx->bytes), seed));
}

void av_murmur3_init(AVMurMur3 *ctx)
{
    av_assert0(vive_murmur_init(ctx->bytes, sizeof(ctx->bytes)));
}

void av_murmur3_update(AVMurMur3 *ctx, const uint8_t *src, size_t len)
{
    av_assert0(vive_murmur_update(ctx->bytes, sizeof(ctx->bytes), src, len));
}

void av_murmur3_final(AVMurMur3 *ctx, uint8_t dst[16])
{
    av_assert0(vive_murmur_finish(ctx->bytes, sizeof(ctx->bytes), dst, 16));
}
