/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_KS_PLANES_H
#define VIVE_PRORES_KS_PLANES_H
#include "transform.h"

static int ks_quant_matrix(ProresContext *ctx, int q, int force,
                           int16_t *scratch_y, int16_t *scratch_c,
                           const int16_t **luma, const int16_t **chroma)
{
    const int slot = force ? 0 : q;
    if (slot < MAX_STORED_Q) {
        *luma = ctx->quants[slot];
        *chroma = ctx->quants_chroma[slot];
    } else {
        if (!vive_prores_ks_scale_matrix(ctx->quant_mat, 64, (uint8_t *)scratch_y, 128, q, HAVE_BIGENDIAN) ||
            !vive_prores_ks_scale_matrix(ctx->quant_chroma_mat, 64, (uint8_t *)scratch_c, 128, q, HAVE_BIGENDIAN))
            return AVERROR_INVALIDDATA;
        *luma = scratch_y;
        *chroma = scratch_c;
    }
    return 0;
}

/* Bind an AVFrame plane to the checked macroblock coordinates for the current
 * field. Both the encoder and its per-thread rate decision use this projection. */
static int ks_prepare_plane(AVCodecContext *avctx, const AVFrame *pic, int plane,
                            int x, int y, int mbs, int16_t *samples)
{
    ProresContext *ctx = avctx->priv_data;
    uint64_t px, py, width, height, row0, blocks;
    if (!vive_prores_ks_plane_geometry(x, y, plane, ctx->chroma_factor, avctx->width, avctx->height,
                                       ctx->cur_picture_idx, ctx->pictures_per_frame,
                                       !!(pic->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST),
                                       &px, &py, &width, &height, &row0, &blocks))
        return AVERROR_INVALIDDATA;
    const ptrdiff_t stride = pic->linesize[plane];
    const ptrdiff_t pitch = stride * ctx->pictures_per_frame;
    const uint16_t *src = (const uint16_t *)(pic->data[plane] + (ptrdiff_t)py * pitch +
                                            (ptrdiff_t)row0 * stride) + px;
    if (plane == 3) {
        int ret = ks_alpha_rows(src, pitch, px, py, width, height, (uint16_t *)samples, mbs, ctx->alpha_bits);
        if (ret < 0)
            return ret;
    } else {
        int ret = ks_color_blocks(src, pitch, px, py, width, height, samples,
                                  mbs, blocks, plane == 1 || plane == 2);
        if (ret < 0)
            return ret;
    }
    return mbs * blocks;
}
#endif
