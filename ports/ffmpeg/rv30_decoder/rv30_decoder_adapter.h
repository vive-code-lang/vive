/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ff_bitstream_state.h"
#include "libavutil/avassert.h"
#ifdef VIVE_RV30_DECODER_LOCAL
#include VIVE_RV30_DECODER_LOCAL
#else
#include "rv30_decoder.h"
#endif

static inline size_t ff_vive_rv30_bytes(const GetBitContext *gb)
{
    return get_bits_bytesize(gb, 1) + AV_INPUT_BUFFER_PADDING_SIZE;
}

static int rv30_parse_slice_header(RV34DecContext *r, GetBitContext *gb, SliceInfo *si)
{
    AVCodecContext *avctx = r->s.avctx;
    uint8_t state[24];
    uint64_t fault, type, quant, pts, w, h, start, rpr;
    vive_ff_load_bits(state, gb);
    av_assert0(vive_rv30_slice(gb->buffer, ff_vive_rv30_bytes(gb), avctx->extradata, avctx->extradata_size,
                               state, sizeof(state), r->orig_width, r->orig_height, r->max_rpr,
                               &fault, &type, &quant, &pts, &w, &h, &start, &rpr));
    vive_ff_store_bits(gb, state);
    *si = (SliceInfo){ .type = type, .quant = quant, .pts = pts, .start = start, .width = w, .height = h };
    if (fault == 2) {
        av_log(avctx, AV_LOG_ERROR, "rpr too large\n");
        return AVERROR_INVALIDDATA;
    }
    if (fault == 3) {
        av_log(avctx, AV_LOG_ERROR, "Insufficient extradata - need at least %d bytes, got %d\n",
               8 + 2 * (int)rpr, avctx->extradata_size);
        return AVERROR(EINVAL);
    }
    return fault ? -1 : 0;
}

static int rv30_decode_intra_types(RV34DecContext *r, GetBitContext *gb, int8_t *dst)
{
    uint8_t state[24];
    ptrdiff_t stride = r->intra_types_stride;
    uint64_t fault;
    vive_ff_load_bits(state, gb);
    av_assert0(vive_rv30_intra(gb->buffer, ff_vive_rv30_bytes(gb), state, sizeof(state),
                               (uint8_t *)dst - stride, 4 * stride + 4, stride, &fault));
    vive_ff_store_bits(gb, state);
    if (fault)
        av_log(r->s.avctx, AV_LOG_ERROR, fault == 1 ? "Incorrect intra prediction code\n" :
                                                     "Incorrect intra prediction mode\n");
    return fault ? -1 : 0;
}

static int rv30_decode_mb_info(RV34DecContext *r)
{
    GetBitContext *gb = &r->gb;
    uint8_t state[24];
    uint64_t type, warning;
    vive_ff_load_bits(state, gb);
    av_assert0(vive_rv30_mb_type(gb->buffer, ff_vive_rv30_bytes(gb), state, sizeof(state),
                                 r->s.pict_type == AV_PICTURE_TYPE_B, &type, &warning));
    vive_ff_store_bits(gb, state);
    if (warning)
        av_log(r->s.avctx, AV_LOG_ERROR, warning == 1 ? "dquant needed\n" : "Incorrect MB type code\n");
    return (int)type;
}

static void rv30_loop_filter(RV34DecContext *r, int row)
{
    MpegEncContext *s = &r->s;
    const int current = row * s->mb_stride, width = s->mb_width;
    const int index = row ? s->mb_stride : 0, first = current - index;
    const size_t count = index + width;
    av_assert0(vive_rv30_filter_masks((const uint8_t *)(s->cur_pic.mb_type + current), width * sizeof(uint32_t),
                                      (uint8_t *)(r->deblock_coefs + current), width * sizeof(uint16_t),
                                      r->cbp_chroma + current, width, width, IS_INTRA(~0U),
                                      MB_TYPE_SEPARATE_DC, HAVE_BIGENDIAN));
    for (int plane = 0; plane < 3; ++plane) {
        int side = plane ? 8 : 16;
        ptrdiff_t stride = plane ? s->uvlinesize : s->linesize;
        ptrdiff_t a = row ? -2 * stride : 0, z = (side - 1) * stride, low = FFMIN(a, z);
        uint8_t *data = s->cur_pic.data[plane] + row * side * stride + low;
        const uint8_t *mask = plane ? r->cbp_chroma + first : (uint8_t *)(r->deblock_coefs + first);
        av_assert0(vive_rv30_filter_plane(data, FFABS(z - a) + width * side, mask, count * (plane ? 1 : 2),
                                         (const uint8_t *)s->cur_pic.qscale_table + first, count, -low,
                                         stride, width, s->mb_stride, index, plane, HAVE_BIGENDIAN));
    }
}

static av_cold int rv30_decode_init(AVCodecContext *avctx)
{
    RV34DecContext *r = avctx->priv_data;
    uint64_t max_rpr, required;
    int ret;
    r->orig_width  = avctx->coded_width;
    r->orig_height = avctx->coded_height;
    av_assert0(vive_rv30_extra(avctx->extradata, avctx->extradata_size, &max_rpr, &required));
    if (!required) {
        av_log(avctx, AV_LOG_ERROR, "Extradata is too small.\n");
        return AVERROR(EINVAL);
    }
    r->rv30 = 1;
    if ((ret = ff_rv34_decode_init(avctx)) < 0)
        return ret;
    r->max_rpr = max_rpr;
    if ((size_t)avctx->extradata_size < required)
        av_log(avctx, AV_LOG_WARNING, "Insufficient extradata - need at least %d bytes, got %d\n",
               (int)required, avctx->extradata_size);
    r->parse_slice_header = rv30_parse_slice_header;
    r->decode_intra_types = rv30_decode_intra_types;
    r->decode_mb_info = rv30_decode_mb_info;
    r->loop_filter = rv30_loop_filter;
    r->luma_dc_quant_i = r->luma_dc_quant_p = rv30_luma_dc_quant;
    ff_rv30dsp_init(&r->rdsp);
    return 0;
}
