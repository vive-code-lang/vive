/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg n8.1.1 ProRes decoder. Copyright 2010–2011 Maxim Poliakovski and Elvis Presley. */
static int prores_vive_slice_thread(AVCodecContext *avctx, void *arg, int jobnr, int threadnr)
{
    const ProresContext *ctx = avctx->priv_data;
    SliceContext *slice = &ctx->slices[jobnr];
    AVFrame *pic = ctx->frame;
    const enum AVPixelFormat fmt = avctx->pix_fmt;
    int full = fmt == AV_PIX_FMT_YUV444P10 || fmt == AV_PIX_FMT_YUVA444P10 ||
               fmt == AV_PIX_FMT_YUV444P12 || fmt == AV_PIX_FMT_YUVA444P12;
    LOCAL_ALIGNED_16(int16_t, luma_q, [64]);
    LOCAL_ALIGNED_16(int16_t, chroma_q, [64]);
    slice->ret = -1;
    struct vive_prores_slice_layout_result s =
        vive_prores_slice_layout(slice->data, slice->data_size, slice->mb_x, slice->mb_y,
                                 ctx->frame_type, ctx->first_field, !!(pic->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST),
                                 full, pic->linesize[0], pic->linesize[1], pic->linesize[2], pic->linesize[3]);
    if (!s.ok) {
        av_log(avctx, AV_LOG_ERROR, "invalid plane data size\n");
        return AVERROR_INVALIDDATA;
    }
    for (int i = 0; i < 64; i++) {
        luma_q[i]   = ctx->qmat_luma[i]   * s.out_scale;
        chroma_q[i] = ctx->qmat_chroma[i] * s.out_scale;
    }
    const uint8_t *src = slice->data + s.out_header;
    int ret = decode_slice_luma(avctx, slice, (uint16_t *)(pic->data[0] + (ptrdiff_t)s.out_yoff),
                                s.out_lstride, src, s.out_y, luma_q);
    if (ret < 0) return ret;
    src += s.out_y;
    if (!(avctx->flags & AV_CODEC_FLAG_GRAY)) {
        ret = decode_slice_chroma(avctx, slice, (uint16_t *)(pic->data[1] + (ptrdiff_t)s.out_uoff),
                                  s.out_cstride, src, s.out_u, chroma_q, s.out_chroma);
        if (ret < 0) return ret;
        ret = decode_slice_chroma(avctx, slice, (uint16_t *)(pic->data[2] + (ptrdiff_t)s.out_voff),
                                  s.out_cstride, src + s.out_u, s.out_v, chroma_q, s.out_chroma);
        if (ret < 0) return ret;
    }
#if CONFIG_LIBVIVE_PRORES_ALPHA
    if (ctx->alpha_info) {
        ret = prores_alpha_slice(avctx, arg, slice, src + s.out_u + s.out_v, s.out_a);
        if (ret < 0) {
            slice->ret = ret;
            return ret;
        }
    }
#else
    if (ctx->alpha_info && pic->data[3] && s.out_a)
        decode_slice_alpha(ctx, (uint16_t *)(pic->data[3] + (ptrdiff_t)s.out_aoff), s.out_lstride,
                           src + s.out_u + s.out_v, s.out_a, slice->mb_count);
#endif
    slice->ret = 0;
    return 0;
}
