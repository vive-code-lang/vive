/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_KS_RATE_H
#define VIVE_PRORES_KS_RATE_H
#include "rate_api.h"

typedef struct KSRateJob {
    AVCodecContext *avctx;
    ProresThreadData *worker;
    int row;
    int blocks[4];
    const int16_t *luma, *chroma;
} KSRateJob;

bool ff_vive_ks_rate_gather(uint64_t handle, uint64_t plane, uint64_t x, uint64_t span)
{
    KSRateJob *job = (KSRateJob *)(uintptr_t)handle;
    ProresContext *ctx = job->avctx->priv_data;
    int count = ks_prepare_plane(job->avctx, ctx->pic, plane, x, job->row, span,
                                 job->worker->blocks[plane]);
    job->blocks[plane] = count;
    return count >= 0;
}

bool ff_vive_ks_rate_alpha(uint64_t handle, uint64_t span, uint64_t *bits)
{
    KSRateJob *job = (KSRateJob *)(uintptr_t)handle;
    int count = ks_alpha_bits(job->avctx->priv_data, (const uint16_t *)job->worker->blocks[3],
                              span, NULL, 0, KS_ALPHA_ESTIMATE);
    if (count < 0)
        return false;
    *bits = count;
    return true;
}

bool ff_vive_ks_rate_matrix(uint64_t handle, uint64_t quant)
{
    KSRateJob *job = (KSRateJob *)(uintptr_t)handle;
    return ks_quant_matrix(job->avctx->priv_data, quant, 0,
                           job->worker->custom_q, job->worker->custom_chroma_q,
                           &job->luma, &job->chroma) >= 0;
}

bool ff_vive_ks_rate_color(uint64_t handle, uint64_t plane, uint64_t *bits, uint64_t *loss)
{
    KSRateJob *job = (KSRateJob *)(uintptr_t)handle;
    int error = 0;
    int count = ks_color_plane(job->avctx->priv_data, job->worker->blocks[plane],
                               job->blocks[plane], plane ? job->chroma : job->luma, NULL, 0, &error);
    if (count < 0)
        return false;
    *bits = count;
    *loss = error;
    return true;
}

static int find_quant_thread(AVCodecContext *avctx, void *arg, int jobnr, int threadnr)
{
    ProresContext *ctx = avctx->priv_data;
    KSRateJob job = { .avctx = avctx, .worker = ctx->tdata + threadnr, .row = jobnr };
    int *row = ctx->slice_q + jobnr * ctx->slices_width;
    return vive_prores_ks_rate_row((uintptr_t)&job, (uint8_t *)job.worker->nodes,
                                   (ctx->slices_width + 1) * TRELLIS_WIDTH * sizeof(*job.worker->nodes),
                                   (uint8_t *)row, ctx->slices_width * sizeof(*row),
                                   ctx->mb_width, ctx->mbs_per_slice, ctx->profile_info->min_quant,
                                   ctx->profile_info->max_quant, ctx->bits_per_mb, ctx->num_planes,
                                   !!ctx->alpha_bits, HAVE_BIGENDIAN) ? 0 : AVERROR_INVALIDDATA;
}
#endif
