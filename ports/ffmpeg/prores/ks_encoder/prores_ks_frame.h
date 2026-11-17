/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_KS_FRAME_H
#define VIVE_PRORES_KS_FRAME_H

typedef struct KSFrameJob {
    AVCodecContext *avctx;
    AVPacket *pkt;
    const AVFrame *pic;
    int *got;
    const int16_t *luma, *chroma;
} KSFrameJob;

bool ff_vive_ks_allocate_packet(uint64_t handle, uint64_t size, uint64_t *rc)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->avctx->priv_data;
    ctx->pic = job->pic;
    *rc = ff_alloc_packet(job->avctx, job->pkt, size + FF_INPUT_BUFFER_MIN_SIZE);
    return true;
}

bool ff_vive_ks_start_frame(uint64_t handle, uint64_t *offset)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    AVCodecContext *a = job->avctx;
    ProresContext *ctx = a->priv_data;
    const AVFrame *pic = job->pic;
    uint8_t *base = job->pkt->data;
    uint8_t *end = ff_prores_kostya_write_frame_header(a, ctx, &base, pic->flags, pic->color_primaries,
                                                       pic->color_trc, pic->colorspace);
    if (!end)
        return false;
    *offset = end - job->pkt->data;
    return true;
}

bool ff_vive_ks_start_picture(uint64_t handle, uint64_t picture, uint64_t at, uint64_t *table)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->avctx->priv_data;
    ctx->cur_picture_idx = picture;
    uint8_t *end = ff_prores_kostya_write_picture_header(ctx, job->pkt->data + at);
    if (!end)
        return false;
    *table = end - job->pkt->data;
    return true;
}

bool ff_vive_ks_quantize(uint64_t handle, uint64_t *rc)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->avctx->priv_data;
    *rc = job->avctx->execute2(job->avctx, find_quant_thread, NULL, NULL, ctx->mb_height);
    return true;
}

bool ff_vive_ks_read_quant(uint64_t handle, uint64_t index, uint64_t *q)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->avctx->priv_data;
    *q = ctx->slice_q[index];
    return true;
}

bool ff_vive_ks_start_slice(uint64_t handle, uint64_t offset, uint64_t planes)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    return vive_prores_ks_slice_prefix(job->pkt->data, job->pkt->size, offset, planes);
}

bool ff_vive_ks_use_quant(uint64_t handle, uint64_t q)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->avctx->priv_data;
    return ks_quant_matrix(ctx, q, ctx->force_quant, ctx->custom_q, ctx->custom_chroma_q,
                           &job->luma, &job->chroma) >= 0;
}

bool ff_vive_ks_grow_packet(uint64_t handle, uint64_t capacity, uint64_t delta, uint64_t maximum, uint64_t *rc)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->avctx->priv_data;
    ctx->frame_size_upper_bound += delta;
    if (!ctx->warn) {
        avpriv_request_sample(job->avctx, "Packet too small: is %i, needs %i (slice: %i). Correct allocation",
                              (int)capacity, (int)delta, (int)maximum);
        ctx->warn = 1;
    }
    *rc = av_grow_packet(job->pkt, delta);
    return true;
}

bool ff_vive_ks_send_color(uint64_t handle, uint64_t plane, uint64_t x, uint64_t y, uint64_t mbs,
                           uint64_t offset, uint64_t room, uint64_t *size)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->avctx->priv_data;
    int n = ks_prepare_plane(job->avctx, job->pic, plane, x, y, mbs, ctx->blocks[0]);
    if (n >= 0) {
        const int count = n;
        const int16_t *matrix = plane ? job->chroma : job->luma;
        n = ks_color_plane(ctx, ctx->blocks[0], count, matrix, job->pkt->data + offset, room, NULL);
        if (n < 0) {
            int exact = ks_color_plane(ctx, ctx->blocks[0], count, matrix, NULL, 0, NULL);
            if (exact >= 0 && (uint64_t)exact / 8 > room)
                n = exact;
        }
    }
    *size = n < 0 ? n : n / 8;
    return true;
}

bool ff_vive_ks_send_alpha(uint64_t handle, uint64_t x, uint64_t y, uint64_t mbs,
                           uint64_t offset, uint64_t room, uint64_t *size)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->avctx->priv_data;
    int n = ks_prepare_plane(job->avctx, job->pic, 3, x, y, mbs, ctx->blocks[0]);
    if (n >= 0) {
        const uint16_t *samples = (const uint16_t *)ctx->blocks[0];
        n = ks_alpha_bits(ctx, samples, mbs, job->pkt->data + offset, room, KS_ALPHA_WRITE);
        if (n < 0) {
            int exact = ks_alpha_bits(ctx, samples, mbs, NULL, 0, KS_ALPHA_SIZE);
            if (exact >= 0 && (uint64_t)exact / 8 > room)
                n = exact;
        }
    }
    *size = n < 0 ? n : n / 8;
    return true;
}

bool ff_vive_ks_end_slice(uint64_t handle, uint64_t offset, uint64_t index, uint64_t planes,
                          uint64_t q, uint64_t y, uint64_t u, uint64_t v, uint64_t size)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    return vive_prores_ks_slice_fields(job->pkt->data, job->pkt->size, offset, index, planes, q, y, u, v, size);
}

bool ff_vive_ks_backfill(uint64_t handle, uint64_t offset, uint64_t value)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    return vive_prores_ks_span_size(job->pkt->data, job->pkt->size, offset, value);
}

bool ff_vive_ks_publish(uint64_t handle, uint64_t size, uint64_t pictures)
{
    KSFrameJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->avctx->priv_data;
    ctx->cur_picture_idx = pictures;
    job->pkt->size = size;
    *job->got = 1;
    return true;
}

static int encode_frame(AVCodecContext *avctx, AVPacket *pkt, const AVFrame *pic, int *got)
{
    ProresContext *ctx = avctx->priv_data;
    KSFrameJob job = { .avctx = avctx, .pkt = pkt, .pic = pic, .got = got };
    uint64_t status;
    return vive_prores_ks_encode_frame((uintptr_t)&job, ctx->pictures_per_frame, ctx->slices_per_picture,
                                       ctx->mb_width, ctx->mb_height, ctx->mbs_per_slice, ctx->num_planes,
                                       ctx->force_quant, ctx->frame_size_upper_bound, &status) ? (int)status : AVERROR_INVALIDDATA;
}
#endif
