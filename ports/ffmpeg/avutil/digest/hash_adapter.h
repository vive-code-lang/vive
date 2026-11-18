/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "hash_abi.h"
#include "digest_catalog.h"
#include "engine_host.h"

typedef struct AVHashContext {
    uint64_t id, family, width, state, checksum;
} AVHashContext;

bool ff_vive_hash_record_bind(uint64_t record, uint64_t id, uint64_t family, uint64_t width, uint64_t state)
{
    AVHashContext *ctx = (void *)(uintptr_t)record;
    ctx->id = id;
    ctx->family = family;
    ctx->width = width;
    ctx->state = state;
    return true;
}

const char *av_hash_names(int index)
{
    uint64_t family, width, offset;
    return vive_hash_shape(index, &family, &width, &offset) ? (const char *)ff_vive_catalog + offset : NULL;
}

const char *av_hash_get_name(const AVHashContext *ctx)
{
    return av_hash_names(ctx->id);
}

int av_hash_get_size(const AVHashContext *ctx)
{
    return ctx->width;
}

int av_hash_alloc(AVHashContext **result, const char *name)
{
    uint64_t record, error;
    *result = NULL;
    av_assert0(vive_hash_open((const uint8_t *)name, av_strnlen(name, 14), sizeof(AVHashContext), &record, &error));
    *result = (void *)(uintptr_t)record;
    return error == 0 ? 0 : error == 1 ? AVERROR(EINVAL) : AVERROR(ENOMEM);
}

void av_hash_init(AVHashContext *ctx)
{
    av_assert0(vive_digest_start(ctx->family, ctx->state, ctx->width, &ctx->checksum));
}

void av_hash_update(AVHashContext *ctx, const uint8_t *src, size_t len)
{
    av_assert0(vive_digest_feed(ctx->family, ctx->state, ctx->checksum, src, len, &ctx->checksum));
}

void av_hash_final(AVHashContext *ctx, uint8_t *dst)
{
    av_assert0(vive_digest_finish(ctx->family, ctx->state, ctx->width, ctx->checksum, dst, ctx->width));
}

static void final_as(AVHashContext *ctx, uint8_t *dst, int size, unsigned mode)
{
    uint8_t bytes[AV_HASH_MAX_SIZE], encoded[AV_BASE64_SIZE(AV_HASH_MAX_SIZE)];
    av_assert0(vive_hash_render(ctx->family, ctx->state, ctx->width, ctx->checksum, mode,
                                bytes, sizeof(bytes), dst, FFMAX(size, 0), encoded, sizeof(encoded),
                                ff_vive_base64_alphabet, sizeof(ff_vive_base64_alphabet)));
}

void av_hash_final_bin(AVHashContext *ctx, uint8_t *dst, int size) { final_as(ctx, dst, size, 0); }
void av_hash_final_hex(AVHashContext *ctx, uint8_t *dst, int size) { final_as(ctx, dst, size, 1); }
void av_hash_final_b64(AVHashContext *ctx, uint8_t *dst, int size) { final_as(ctx, dst, size, 2); }

void av_hash_freep(AVHashContext **ctx)
{
    if (*ctx) {
        av_assert0(vive_hash_drop((uintptr_t)*ctx, (*ctx)->family, (*ctx)->state));
        *ctx = NULL;
    }
}
