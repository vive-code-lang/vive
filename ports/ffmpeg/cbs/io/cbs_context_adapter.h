/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cbs_io.h>

typedef struct FFViveCBSContext {
    CodedBitstreamContext **slot, **output;
    const CodedBitstreamType *type;
    void *log;
} FFViveCBSContext;

static FFViveCBSContext *cbs_io_context(uint64_t h)
{
    return (FFViveCBSContext *)(uintptr_t)h;
}

bool CBS_IO_CODEC(uint64_t h, uint64_t i, uint64_t *id, uint64_t *size, uint64_t *options)
{
    const CodedBitstreamType *type = cbs_io_context(h)->type = cbs_type_table[i];
    *id = type->codec_id;
    *size = type->priv_data_size;
    *options = type->priv_class != NULL;
    return true;
}

bool CBS_IO_NEW_CONTEXT(uint64_t h)
{
    FFViveCBSContext *j = cbs_io_context(h);
    CodedBitstreamContext *ctx = *j->slot = av_mallocz(sizeof(*ctx));
    if (!ctx)
        return false;
    ctx->log_ctx = j->log;
    ctx->codec = j->type;
    return true;
}

bool CBS_IO_NEW_PRIVATE(uint64_t h, uint64_t size)
{
    CodedBitstreamContext *ctx = *cbs_io_context(h)->slot;
    ctx->priv_data = av_mallocz(size);
    return ctx->priv_data != NULL;
}

bool CBS_IO_DEFAULTS(uint64_t h)
{
    CodedBitstreamContext *ctx = *cbs_io_context(h)->slot;
    *(const AVClass **)ctx->priv_data = ctx->codec->priv_class;
    av_opt_set_defaults(ctx->priv_data);
    return true;
}

bool CBS_IO_PUBLISH_CONTEXT(uint64_t h)
{
    FFViveCBSContext *j = cbs_io_context(h);
    CodedBitstreamContext *ctx = *j->slot;
    ctx->trace_level = AV_LOG_TRACE;
    ctx->trace_context = ctx;
    *j->output = ctx;
    return true;
}

bool CBS_IO_DROP_CONTEXT(uint64_t h)
{
    av_freep(cbs_io_context(h)->slot);
    return true;
}

bool CBS_IO_FLUSH_HOOK(uint64_t h)
{
    CodedBitstreamContext *ctx = *cbs_io_context(h)->slot;
    ctx->codec->flush(ctx);
    return true;
}

bool CBS_IO_CLOSE_HOOK(uint64_t h)
{
    CodedBitstreamContext *ctx = *cbs_io_context(h)->slot;
    ctx->codec->close(ctx);
    return true;
}

bool CBS_IO_DROP_WRITER(uint64_t h)
{
    av_freep(&(*cbs_io_context(h)->slot)->write_buffer);
    return true;
}

bool CBS_IO_HAS_OPTIONS(uint64_t h, uint64_t *has)
{
    CodedBitstreamContext *ctx = *cbs_io_context(h)->slot;
    *has = ctx->codec->priv_class && ctx->priv_data;
    return true;
}

bool CBS_IO_DROP_OPTIONS(uint64_t h)
{
    av_opt_free((*cbs_io_context(h)->slot)->priv_data);
    return true;
}

bool CBS_IO_DROP_PRIVATE(uint64_t h)
{
    av_freep(&(*cbs_io_context(h)->slot)->priv_data);
    return true;
}

av_cold int CBS_FUNC(init)(CodedBitstreamContext **output, enum AVCodecID id, void *log)
{
    CodedBitstreamContext *ctx = NULL;
    FFViveCBSContext j = { .slot = &ctx, .output = output, .log = log };
    uint64_t status;
    if (!VIVE_CBS_ROOT(io_open)((uintptr_t)&j, id, FF_ARRAY_ELEMS(cbs_type_table),
                                AVERROR(EINVAL), AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

av_cold void CBS_FUNC(flush)(CodedBitstreamContext *ctx)
{
    FFViveCBSContext j = { .slot = &ctx };
    VIVE_CBS_ROOT(io_flush)((uintptr_t)&j, ctx->codec->flush != NULL);
}

av_cold void CBS_FUNC(close)(CodedBitstreamContext **slot)
{
    FFViveCBSContext j = { .slot = slot };
    VIVE_CBS_ROOT(io_close)((uintptr_t)&j, *slot != NULL, *slot && (*slot)->codec->close);
}
