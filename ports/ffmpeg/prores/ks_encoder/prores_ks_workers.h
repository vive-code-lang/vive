/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_KS_WORKERS_H
#define VIVE_PRORES_KS_WORKERS_H

bool ff_vive_ks_reserve_slices(uint64_t job, uint64_t *rc)
{
    ProresContext *ctx = (void *)(uintptr_t)job;
    ctx->slice_q = av_malloc_array(ctx->slices_per_picture, sizeof(*ctx->slice_q));
    *rc = ctx->slice_q ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_ks_reserve_threads(uint64_t job, uint64_t threads, uint64_t *rc)
{
    ProresContext *ctx = (void *)(uintptr_t)job;
    ctx->tdata = av_calloc(threads, sizeof(*ctx->tdata));
    *rc = ctx->tdata ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_ks_reserve_nodes(uint64_t job, uint64_t thread, uint64_t low, uint64_t high, uint64_t *rc)
{
    ProresContext *ctx = (void *)(uintptr_t)job;
    ProresThreadData *td = ctx->tdata + thread;
    td->nodes = av_malloc_array(ctx->slices_width + 1, TRELLIS_WIDTH * sizeof(*td->nodes));
    *rc = td->nodes ? 0 : AVERROR(ENOMEM);
    return !td->nodes || vive_prores_ks_seed_nodes((uint8_t *)td->nodes,
                                                   TRELLIS_WIDTH * sizeof(*td->nodes),
                                                   low, high);
}

bool ff_vive_ks_has_workers(uint64_t job, uint64_t *present)
{
    const ProresContext *ctx = (const void *)(uintptr_t)job;
    *present = !!ctx->tdata;
    return true;
}

bool ff_vive_ks_release_nodes(uint64_t job, uint64_t thread)
{
    ProresContext *ctx = (void *)(uintptr_t)job;
    av_freep(&ctx->tdata[thread].nodes);
    return true;
}

bool ff_vive_ks_release_workers(uint64_t job)
{
    ProresContext *ctx = (void *)(uintptr_t)job;
    av_freep(&ctx->tdata);
    av_freep(&ctx->slice_q);
    return true;
}

static av_cold int encode_close(AVCodecContext *avctx)
{
    return vive_prores_ks_close_workers((uintptr_t)avctx->priv_data, avctx->thread_count) ?
           0 : AVERROR_INVALIDDATA;
}
#endif
