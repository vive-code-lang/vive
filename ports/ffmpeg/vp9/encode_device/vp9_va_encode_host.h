/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "vp9_encode_device.h"

static int vaapi_encode_vp9_init_sequence_params(AVCodecContext *avctx)
{
    FFHWBaseEncodeContext *base = avctx->priv_data;
    VAAPIEncodeContext *va = avctx->priv_data;
    VAEncSequenceParameterBufferVP9 *s = va->codec_sequence_params;
    VAEncPictureParameterBufferVP9 *pic = va->codec_picture_params;
    uint64_t w, h, automatic, rate, period, sw, sh, dw, dh;
    av_assert0(vive_vp9_va_sequence(avctx->width, avctx->height, va->va_rc_mode & VA_RC_CQP,
               va->va_bit_rate, base->gop_size, s->bits_per_second, s->intra_period,
               &w, &h, &automatic, &rate, &period, &sw, &sh, &dw, &dh));
    s->max_frame_width = w;
    s->max_frame_height = h;
    s->kf_auto = automatic;
    s->bits_per_second = rate;
    s->intra_period = period;
    pic->frame_width_src = sw;
    pic->frame_height_src = sh;
    pic->frame_width_dst = dw;
    pic->frame_height_dst = dh;
    return 0;
}

static int vaapi_encode_vp9_init_picture_params(AVCodecContext *avctx, FFHWBaseEncodePicture *pic)
{
    VAAPIEncodeVP9Context *ctx = avctx->priv_data;
    FFHWBaseEncodeContext *base = avctx->priv_data;
    VAAPIEncodePicture *va = pic->priv;
    VAAPIEncodeVP9Picture *hw = pic->codec_priv;
    VAEncPictureParameterBufferVP9 *p = va->codec_picture_params;
    uint32_t rows[MAX_REFERENCE_LIST_NUM * MAX_PICTURE_REFERENCES][2];
    unsigned count = 0;
    uint64_t valid, slot, refresh, columns, inter, show, q;
#define FLAG(name) p->ref_flags.bits.name
    uint8_t flags[] = { FLAG(force_kf), FLAG(ref_frame_ctrl_l0), FLAG(ref_frame_ctrl_l1),
                        FLAG(ref_last_idx), FLAG(ref_last_sign_bias), FLAG(ref_gf_idx), FLAG(ref_gf_sign_bias) };
    for (unsigned list = 0; list < MAX_REFERENCE_LIST_NUM; list++) {
        for (int j = 0; j < pic->nb_refs[list]; j++) {
            FFHWBaseEncodePicture *ref = pic->refs[list][j];
            rows[count][0] = ((VAAPIEncodeVP9Picture *)ref->codec_priv)->slot;
            rows[count++][1] = ((VAAPIEncodePicture *)ref->priv)->recon_surface;
        }
    }
    av_assert0(vive_vp9_va_encode_picture((uint8_t *)rows, count * sizeof(*rows), flags, sizeof(flags),
               (uint8_t *)p->reference_frames, sizeof(p->reference_frames), HAVE_BIGENDIAN,
               pic->type, pic->b_depth, base->max_b_depth, pic->nb_refs[0], pic->nb_refs[1],
               p->frame_width_src, pic->display_order, pic->encode_order,
               ctx->q_idx_idr, ctx->q_idx_p, ctx->q_idx_b, &valid, &slot, &refresh, &columns, &inter, &show, &q));
    av_assert0(valid);
    FLAG(force_kf) = flags[0];
    FLAG(ref_frame_ctrl_l0) = flags[1];
    FLAG(ref_frame_ctrl_l1) = flags[2];
    FLAG(ref_last_idx) = flags[3];
    FLAG(ref_last_sign_bias) = flags[4];
    FLAG(ref_gf_idx) = flags[5];
    FLAG(ref_gf_sign_bias) = flags[6];
#undef FLAG
    hw->slot = slot;
    p->reconstructed_frame = va->recon_surface;
    p->coded_buf = va->output_buffer;
    p->log2_tile_columns = columns;
    p->refresh_frame_flags = refresh;
    p->pic_flags.bits.frame_type = inter;
    p->pic_flags.bits.show_frame = show;
    p->luma_ac_qindex = q;
    p->luma_dc_qindex_delta = p->chroma_ac_qindex_delta = p->chroma_dc_qindex_delta = 0;
    p->filter_level = ctx->loop_filter_level;
    p->sharpness_level = ctx->loop_filter_sharpness;
    if (!refresh)
        av_log(avctx, AV_LOG_DEBUG, "Pic %"PRId64" not stored.\n", pic->display_order);
    else
        av_log(avctx, AV_LOG_DEBUG, "Pic %"PRId64" stored in slot %d.\n", pic->display_order, hw->slot);
    return 0;
}

static av_cold int vaapi_encode_vp9_get_encoder_caps(AVCodecContext *avctx)
{
    FFHWBaseEncodeContext *ctx = avctx->priv_data;
    uint64_t w, h;
    av_assert0(vive_vp9_va_geometry(avctx->width, avctx->height, &w, &h));
    ctx->surface_width = w;
    ctx->surface_height = h;
    return 0;
}

static av_cold int vaapi_encode_vp9_configure(AVCodecContext *avctx)
{
    VAAPIEncodeVP9Context *priv = avctx->priv_data;
    VAAPIEncodeContext *ctx = avctx->priv_data;
    uint64_t idr, p, b;
    av_assert0(vive_vp9_va_quantizers(ctx->rc_mode->quality, (uint32_t)ctx->rc_quality,
               av_float2int(avctx->i_quant_factor), av_float2int(avctx->i_quant_offset),
               av_float2int(avctx->b_quant_factor), av_float2int(avctx->b_quant_offset), &idr, &p, &b));
    priv->q_idx_idr = idr;
    priv->q_idx_p = p;
    priv->q_idx_b = b;
    ctx->roi_quant_range = VP9_MAX_QUANT;
    return 0;
}
