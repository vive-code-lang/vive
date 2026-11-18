/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The CPU and Vulkan encoders share these FFmpeg context fields. Publish each
 * group before the next fallible operation so callers see the same partial
 * initialization and diagnostics on refusal. */
#include "ks_config_api.h"
#include "ks_config_tables.h"

av_cold int ff_prores_kostya_encode_init(AVCodecContext *avctx, ProresContext *ctx,
                                         enum AVPixelFormat pix_fmt)
{
    const int interlaced = !!(avctx->flags & AV_CODEC_FLAG_INTERLACED_DCT);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(pix_fmt);
    const int has_alpha = desc && (desc->flags & AV_PIX_FMT_FLAG_ALPHA);
    const int subsampled = desc && (desc->log2_chroma_w || desc->log2_chroma_h);
    uint64_t status, profile, alpha, notices;
    uint64_t columns, rows, across, slices, pictures, planes, factor, y, c;
    uint64_t force, rate, upper;

    avctx->bits_per_raw_sample = 10;
    ctx->scantable = interlaced ? ff_prores_interlaced_scan : ff_prores_progressive_scan;
    if (!vive_prores_ks_config_format(ctx->mbs_per_slice, ctx->profile, ctx->alpha_bits,
                                     has_alpha, subsampled, &status, &profile, &alpha, &notices))
        return AVERROR_INVALIDDATA;
    if (status == 1) {
        av_log(avctx, AV_LOG_ERROR, "there should be an integer power of two MBs per slice\n");
        return AVERROR(EINVAL);
    }
    ctx->profile = profile;
    if (notices & 1)
        av_log(avctx, AV_LOG_INFO, "Autoselected %s. It can be overridden through -profile option.\n",
               profile == PRORES_PROFILE_4444 ? "4:4:4:4 profile because of the used input colorspace"
                                              : "HQ profile to keep best quality");
    if (notices & 2)
        av_log(avctx, AV_LOG_WARNING, "Profile selected will not encode alpha. Override with -profile if needed.\n");
    ctx->alpha_bits = alpha;
    if (status == 2) {
        av_log(avctx, AV_LOG_ERROR, "alpha bits should be 0, 8 or 16\n");
        return AVERROR(EINVAL);
    }
    if (has_alpha)
        avctx->bits_per_coded_sample = 32;

    if (!vive_prores_ks_config_layout(avctx->width, avctx->height, interlaced, ctx->mbs_per_slice,
                                     alpha, pix_fmt == AV_PIX_FMT_YUV422P10, profile, ctx->quant_sel,
                                     &columns, &rows, &across, &slices, &pictures, &planes, &factor, &y, &c))
        return AVERROR_INVALIDDATA;
    ctx->profile_info = &ks_profiles[profile];
    ctx->num_planes = planes;
    ctx->chroma_factor = factor;
    ctx->mb_width = columns;
    ctx->mb_height = rows;
    ctx->slices_width = across;
    ctx->slices_per_picture = slices;
    ctx->pictures_per_frame = pictures;
    ctx->quant_mat = ks_quant_matrices[y];
    ctx->quant_chroma_mat = ks_quant_matrices[c];

    if (!vive_prores_ks_config_budget(ctx->quant_mat, 64, ctx->quant_chroma_mat, 64,
                                     (uint8_t *)ctx->quants, sizeof(ctx->quants),
                                     (uint8_t *)ctx->quants_chroma, sizeof(ctx->quants_chroma),
                                     HAVE_BIGENDIAN, strlen(ctx->vendor), avctx->global_quality,
                                     FF_QP2LAMBDA, ctx->bits_per_mb, profile, factor, alpha,
                                     ctx->mbs_per_slice, columns, rows, slices, pictures,
                                     &status, &force, &rate, &upper))
        return AVERROR_INVALIDDATA;
    if (status == 1) {
        av_log(avctx, AV_LOG_ERROR, "vendor ID should be 4 bytes\n");
        return AVERROR_INVALIDDATA;
    }
    ctx->force_quant = force;
    if (status == 2) {
        av_log(avctx, AV_LOG_ERROR, "too few bits per MB, please set at least 128\n");
        return AVERROR_INVALIDDATA;
    }
    if (status == 3) {
        av_log(avctx, AV_LOG_ERROR, "too large quantiser, maximum is 64\n");
        return AVERROR_INVALIDDATA;
    }
    ctx->bits_per_mb = rate;
    ctx->frame_size_upper_bound = upper;
    avctx->codec_tag = ctx->profile_info->tag;
    avctx->profile = profile;
    av_log(avctx, AV_LOG_DEBUG, "profile %d, %d slices, interlacing: %s, %d bits per MB\n",
           ctx->profile, ctx->slices_per_picture * ctx->pictures_per_frame,
           interlaced ? "yes" : "no", ctx->bits_per_mb);
    av_log(avctx, AV_LOG_DEBUG, "frame size upper bound: %d\n", ctx->frame_size_upper_bound);
    return 0;
}
