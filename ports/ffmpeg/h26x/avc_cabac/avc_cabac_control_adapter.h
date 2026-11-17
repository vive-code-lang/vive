/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "avc_cabac_control.h"

typedef struct AVCMacroblock {
    const H264Context *h;
    H264SliceContext *sl;
    const uint8_t *scan, *scan8x8;
} AVCMacroblock;

static inline AVCMacroblock *avc_mb(uint64_t h) { return (AVCMacroblock *)(uintptr_t)h; }

bool ff_vive_avc_mb_geometry(uint64_t h, uint64_t *x, uint64_t *y, uint64_t *stride, uint64_t *kind,
                             uint64_t *aff, uint64_t *prev, uint64_t *next, uint64_t *chroma,
                             uint64_t *depth, uint64_t *allow)
{
    AVCMacroblock *j = avc_mb(h);
    *x = j->sl->mb_x; *y = j->sl->mb_y;
    *stride = j->h->mb_stride; *kind = j->sl->slice_type_nos;
    *aff = FRAME_MBAFF(j->h);
    *prev = j->sl->prev_mb_skipped; *next = j->sl->next_mb_skipped;
    *chroma = j->h->ps.sps->chroma_format_idc; *depth = j->h->ps.sps->bit_depth_luma;
    *allow = j->h->ps.pps->transform_8x8_mode;
    return true;
}

bool ff_vive_avc_mb_address(uint64_t h, uint64_t xy)
{
    AVCMacroblock *j = avc_mb(h);
    j->sl->mb_xy = xy;
    ff_tlog(j->h->avctx, "pic:%d mb:%d/%d\n", j->h->poc.frame_num, j->sl->mb_x, j->sl->mb_y);
    return true;
}

bool ff_vive_avc_mb_skip(uint64_t h, uint64_t x, uint64_t y, uint64_t *skip)
{
    AVCMacroblock *j = avc_mb(h);
    *skip = decode_cabac_mb_skip(j->h, j->sl, x, y);
    return true;
}

bool ff_vive_avc_mb_provisional(uint64_t h, uint64_t xy)
{
    avc_mb(h)->h->cur_pic.mb_type[xy] = MB_TYPE_SKIP;
    return true;
}

bool ff_vive_avc_mb_next_skip(uint64_t h, uint64_t skip)
{
    avc_mb(h)->sl->next_mb_skipped = skip;
    return true;
}

bool ff_vive_avc_mb_field(uint64_t h)
{
    AVCMacroblock *j = avc_mb(h);
    j->sl->mb_mbaff = j->sl->mb_field_decoding_flag = decode_cabac_field_decoding_flag(j->h, j->sl);
    return true;
}

bool ff_vive_avc_mb_finish_skip(uint64_t h)
{
    AVCMacroblock *j = avc_mb(h);
    decode_mb_skip(j->h, j->sl);
    j->h->cbp_table[j->sl->mb_xy] = 0;
    j->h->chroma_pred_mode_table[j->sl->mb_xy] = 0;
    j->sl->last_qscale_diff = 0;
    return true;
}

bool ff_vive_avc_mb_neighbors(uint64_t h)
{
    AVCMacroblock *j = avc_mb(h);
    j->sl->prev_mb_skipped = 0;
    fill_decode_neighbors(j->h, j->sl, -MB_FIELD(j->sl));
    return true;
}

bool ff_vive_avc_mb_mode(uint64_t h, uint64_t *flags, uint64_t *parts, uint64_t *pattern,
                         uint64_t *pred, uint64_t *field)
{
    H264SliceContext *sl = avc_mb(h)->sl;
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    *field = MB_FIELD(sl);
    if (!vive_avc_cabac_mode(AVC_INPUT(sl, io), sl->slice_type_nos, sl->slice_type == AV_PICTURE_TYPE_SI,
                            sl->left_type[LTOP], sl->top_type, sl->cabac.bytestream - sl->cabac.bytestream_start,
                            &io.low, &io.range, &io.consumed, flags, parts, pattern, pred))
        return false;
    ff_vive_cabac_advance(&sl->cabac, io.low, io.range, io.consumed);
    return true;
}

bool ff_vive_avc_mb_register(uint64_t h, uint64_t intra, uint64_t pred)
{
    AVCMacroblock *j = avc_mb(h);
    if (intra)
        j->sl->intra16x16_pred_mode = pred;
    j->h->slice_table[j->sl->mb_xy] = j->sl->slice_num;
    return true;
}

bool ff_vive_avc_mb_pcm_position(uint64_t h, uint64_t *low, uint64_t *left, uint64_t *precision)
{
    CABACContext *c = &avc_mb(h)->sl->cabac;
    *low = (uint32_t)c->low;
    *left = c->bytestream_end - c->bytestream;
    *precision = CABAC_BITS;
    return true;
}

bool ff_vive_avc_mb_pcm_restart(uint64_t h, uint64_t back, uint64_t size, uint64_t *status)
{
    H264SliceContext *sl = avc_mb(h)->sl;
    const uint8_t *ptr = sl->cabac.bytestream - back;
    sl->intra_pcm_ptr = ptr;
    ptr += size;
    *status = ff_init_cabac_decoder(&sl->cabac, ptr, sl->cabac.bytestream_end - ptr);
    return true;
}

bool ff_vive_avc_mb_pcm_record(uint64_t h, uint64_t mode, uint64_t pattern, uint64_t nnz)
{
    AVCMacroblock *j = avc_mb(h);
    int at = j->sl->mb_xy;
    j->h->cbp_table[at] = pattern;
    j->h->chroma_pred_mode_table[at] = 0;
    j->h->cur_pic.qscale_table[at] = 0;
    memset(j->h->non_zero_count[at], nnz, 48);
    j->h->cur_pic.mb_type[at] = mode;
    j->sl->last_qscale_diff = 0;
    return true;
}

bool ff_vive_avc_mb_prediction(uint64_t h, uint64_t mode, uint64_t parts, uint64_t allow,
                               uint64_t *updated, uint64_t *transform, uint64_t *status)
{
    AVCMacroblock *j = avc_mb(h);
    int flags = mode, enabled = allow;
    *status = ff_vive_avc_prediction(j->h, j->sl, &flags, parts, &enabled);
    *updated = flags; *transform = enabled;
    return true;
}

bool ff_vive_avc_mb_luma_pattern(uint64_t h, uint64_t *v)
{
    *v = decode_cabac_mb_cbp_luma(avc_mb(h)->sl);
    return true;
}

bool ff_vive_avc_mb_chroma_pattern(uint64_t h, uint64_t *v)
{
    *v = decode_cabac_mb_cbp_chroma(avc_mb(h)->sl);
    return true;
}

bool ff_vive_avc_mb_gray_chroma(uint64_t h)
{
    av_log(avc_mb(h)->h->avctx, AV_LOG_ERROR, "gray chroma\n");
    return true;
}

bool ff_vive_avc_mb_store_pattern(uint64_t h, uint64_t cbp)
{
    AVCMacroblock *j = avc_mb(h);
    j->h->cbp_table[j->sl->mb_xy] = j->sl->cbp = cbp;
    return true;
}

bool ff_vive_avc_mb_transform(uint64_t h, uint64_t *bit)
{
    H264SliceContext *sl = avc_mb(h)->sl;
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    if (!vive_avc_cabac_flag(AVC_INPUT(sl, io), 399 + sl->neighbor_transform_size,
                             &io.low, &io.range, &io.consumed, bit))
        return false;
    ff_vive_cabac_advance(&sl->cabac, io.low, io.range, io.consumed);
    return true;
}

bool ff_vive_avc_mb_neighbor_counts(uint64_t h, uint64_t mode)
{
    AVCMacroblock *j = avc_mb(h);
    H264SliceContext *sl = j->sl;
    return vive_avc_cabac_neighbor_counts(sl->non_zero_count_cache, sizeof(sl->non_zero_count_cache),
                                         (uint32_t)j->h->x264_build, mode, sl->left_type[LEFT(0)],
                                         sl->left_type[LEFT(1)], sl->top_type);
}

bool ff_vive_avc_mb_store_type(uint64_t h, uint64_t mode)
{
    AVCMacroblock *j = avc_mb(h);
    j->h->cur_pic.mb_type[j->sl->mb_xy] = mode;
    return true;
}

bool ff_vive_avc_mb_quantizer(uint64_t h, uint64_t *status, uint64_t *qp)
{
    AVCMacroblock *j = avc_mb(h);
    H264SliceContext *sl = j->sl;
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    uint64_t delta, action;
    if (!vive_avc_cabac_qp(AVC_INPUT(sl, io), sl->qscale, sl->last_qscale_diff, j->h->ps.sps->bit_depth_luma,
                           &io.low, &io.range, &io.consumed, &delta, qp, &action))
        return false;
    ff_vive_cabac_advance(&sl->cabac, io.low, io.range, io.consumed);
    *status = 0;
    if (action == 2) {
        av_log(j->h->avctx, AV_LOG_ERROR, "cabac decode of qscale diff failed at %d %d\n", sl->mb_x, sl->mb_y);
        *status = (uint64_t)-1;
        return true;
    }
    sl->last_qscale_diff = delta;
    if (action) {
        sl->qscale = *qp;
        sl->chroma_qp[0] = get_chroma_qp(j->h->ps.pps, 0, sl->qscale);
        sl->chroma_qp[1] = get_chroma_qp(j->h->ps.pps, 1, sl->qscale);
    }
    return true;
}

bool ff_vive_avc_mb_scan(uint64_t h, uint64_t field, uint64_t zero)
{
    AVCMacroblock *j = avc_mb(h);
    const uint8_t *const normal[2][2] = {{j->h->zigzag_scan, j->h->zigzag_scan_q0},
                                         {j->h->field_scan, j->h->field_scan_q0}};
    const uint8_t *const wide[2][2] = {{j->h->zigzag_scan8x8, j->h->zigzag_scan8x8_q0},
                                       {j->h->field_scan8x8, j->h->field_scan8x8_q0}};
    j->scan = normal[field][zero];
    j->scan8x8 = wide[field][zero];
    return true;
}

bool ff_vive_avc_mb_luma(uint64_t h, uint64_t plane, uint64_t type, uint64_t cbp)
{
    AVCMacroblock *j = avc_mb(h);
    decode_cabac_luma_residual(j->h, j->sl, j->scan, j->scan8x8, j->h->pixel_shift, type, cbp, plane);
    return true;
}

bool ff_vive_avc_mb_dc(uint64_t h, uint64_t plane, uint64_t block, uint64_t count)
{
    AVCMacroblock *j = avc_mb(h);
    int16_t *data = j->sl->mb + (block << j->h->pixel_shift);
    if (count == 8)
        decode_cabac_residual_dc_422(j->h, j->sl, data, 3, CHROMA_DC_BLOCK_INDEX + plane, ff_h264_chroma422_dc_scan, 8);
    else
        decode_cabac_residual_dc(j->h, j->sl, data, 3, CHROMA_DC_BLOCK_INDEX + plane, ff_h264_chroma_dc_scan, 4);
    return true;
}

bool ff_vive_avc_mb_ac(uint64_t h, uint64_t plane, uint64_t index, uint64_t block, uint64_t table)
{
    AVCMacroblock *j = avc_mb(h);
    const uint32_t *qmul = j->h->ps.pps->dequant4_coeff[table][j->sl->chroma_qp[plane]];
    decode_cabac_residual_nondc(j->h, j->sl, j->sl->mb + (block << j->h->pixel_shift),
                                4, index, j->scan + 1, qmul, 15);
    return true;
}

bool ff_vive_avc_mb_clear(uint64_t h, uint64_t plane)
{
    fill_rectangle(&avc_mb(h)->sl->non_zero_count_cache[scan8[16 * plane]], 4, 4, 8, 0, 1);
    return true;
}

bool ff_vive_avc_mb_no_delta(uint64_t h)
{
    avc_mb(h)->sl->last_qscale_diff = 0;
    return true;
}

bool ff_vive_avc_mb_finish(uint64_t h)
{
    AVCMacroblock *j = avc_mb(h);
    j->h->cur_pic.qscale_table[j->sl->mb_xy] = j->sl->qscale;
    write_back_non_zero_count(j->h, j->sl);
    return true;
}

int ff_h264_decode_mb_cabac(const H264Context *h, H264SliceContext *sl)
{
    AVCMacroblock j = { .h = h, .sl = sl };
    uint64_t status;
    return vive_avc_cabac_macroblock((uintptr_t)&j, AVERROR_INVALIDDATA, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}
