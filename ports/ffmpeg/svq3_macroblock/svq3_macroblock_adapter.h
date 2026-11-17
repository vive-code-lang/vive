/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "vive_ff_bitstream_state.h"
#ifdef VIVE_SVQ3_MACROBLOCK_LOCAL
#include VIVE_SVQ3_MACROBLOCK_LOCAL
#else
#include "svq3_macroblock.h"
#endif

static void svq3_mc_dir_part(SVQ3Context *, int, int, int, int, int, int, int, int, int, int);
static int svq3_mc_dir(SVQ3Context *, int, int, int, int);
static int svq3_decode_block(GetBitContext *, int16_t *, int, int);

static SVQ3Context *svmb_context(uint64_t token) { return (SVQ3Context *)(uintptr_t)token; }
static size_t svmb_ring_size(const SVQ3Context *s) { return s->mb_stride * (size_t)16; }
static size_t svmb_map_size(const SVQ3Context *s) { return (s->mb_height + 1) * (size_t)s->mb_stride * sizeof(*s->mb2br_xy); }
static size_t svmb_motion_size(const SVQ3Context *s) { return s->mb_height * (size_t)4 * s->b_stride * sizeof(*s->cur_pic->motion_val[0]); }
static size_t svmb_packet_size(const GetBitContext *gb) { return get_bits_bytesize(gb, 1) + (size_t)AV_INPUT_BUFFER_PADDING_SIZE; }

bool ff_vive_svmb_availability(uint64_t token, uint64_t top, uint64_t left)
{
    SVQ3Context *s = svmb_context(token);
    s->top_samples_available = top;
    s->left_samples_available = left;
    return true;
}

bool ff_vive_svmb_colocated(uint64_t token, uint64_t *kind)
{
    SVQ3Context *s = svmb_context(token);
    *kind = s->next_pic->mb_type[s->mb_xy];
    return true;
}

bool ff_vive_svmb_direct(uint64_t token, uint64_t x, uint64_t y, uint64_t dir)
{
    svq3_mc_dir_part(svmb_context(token), x, y, 16, 16, 0, 0, 0, 0, dir, dir);
    return true;
}

bool ff_vive_svmb_motion(uint64_t token, uint64_t size, uint64_t mode, uint64_t dir, uint64_t avg, uint64_t *status)
{
    *status = svq3_mc_dir(svmb_context(token), size, mode, dir, avg);
    return true;
}

bool ff_vive_svmb_precision(uint64_t token, uint64_t *mode)
{
    SVQ3Context *s = svmb_context(token);
    uint8_t state[24] = {0};
    vive_ff_load_bits(state, &s->gb_slice);
    bool ok = vive_svq3_mb_precision(s->gb_slice.buffer, svmb_packet_size(&s->gb_slice), state, sizeof(state),
                                    s->halfpel_flag, s->thirdpel_flag, mode);
    vive_ff_store_bits(&s->gb_slice, state);
    return ok;
}

bool ff_vive_svmb_neighbors(uint64_t token, uint64_t dir)
{
    SVQ3Context *s = svmb_context(token);
    return vive_svq3_mb_neighbors((const uint8_t *)s->intra4x4_pred_mode, svmb_ring_size(s),
               (const uint8_t *)s->mb2br_xy, svmb_map_size(s), (const uint8_t *)s->cur_pic->motion_val[dir],
               svmb_motion_size(s), (uint8_t *)s->mv_cache[dir], sizeof(s->mv_cache[dir]),
               (uint8_t *)s->ref_cache[dir], sizeof(s->ref_cache[dir]), s->mb_x, s->mb_y, s->mb_xy,
               s->mb_width, s->mb_stride, s->b_stride, HAVE_BIGENDIAN);
}

bool ff_vive_svmb_zero_motion(uint64_t token, uint64_t dir)
{
    SVQ3Context *s = svmb_context(token);
    return vive_svq3_mb_zero_motion((uint8_t *)s->cur_pic->motion_val[dir], svmb_motion_size(s),
                                    s->mb_x, s->mb_y, s->b_stride);
}

bool ff_vive_svmb_small(uint64_t token, uint64_t raw, uint64_t *fault, uint64_t *detail)
{
    SVQ3Context *s = svmb_context(token);
    uint8_t state[24] = {0};
    uint64_t top, left;
    vive_ff_load_bits(state, &s->gb_slice);
    bool ok = vive_svq3_mb_small(s->gb_slice.buffer, svmb_packet_size(&s->gb_slice), state, sizeof(state),
                (const uint8_t *)s->mb2br_xy, svmb_map_size(s), scan8, sizeof(scan8),
                (uint8_t *)s->intra4x4_pred_mode, svmb_ring_size(s), (uint8_t *)s->intra4x4_pred_mode_cache,
                sizeof(s->intra4x4_pred_mode_cache), s->mb_x, s->mb_y, s->mb_xy, s->mb_stride,
                raw, HAVE_BIGENDIAN, &top, &left, fault, detail);
    if (ok) {
        s->top_samples_available = top;
        s->left_samples_available = left;
        vive_ff_store_bits(&s->gb_slice, state);
    }
    return ok;
}

bool ff_vive_svmb_check_small(uint64_t token)
{
    SVQ3Context *s = svmb_context(token);
    ff_h264_check_intra4x4_pred_mode(s->intra4x4_pred_mode_cache, s->avctx,
                                      s->top_samples_available, s->left_samples_available);
    return true;
}

bool ff_vive_svmb_large(uint64_t token, uint64_t dir, uint64_t *result)
{
    SVQ3Context *s = svmb_context(token);
    s->intra16x16_pred_mode = ff_h264_check_intra_pred_mode(s->avctx, s->top_samples_available,
                                                           s->left_samples_available, dir, 0);
    *result = s->intra16x16_pred_mode;
    return true;
}

bool ff_vive_svmb_reset(uint64_t token, uint64_t kind)
{
    SVQ3Context *s = svmb_context(token);
    return vive_svq3_mb_reset((uint8_t *)s->intra4x4_pred_mode, svmb_ring_size(s),
               s->non_zero_count_cache, sizeof(s->non_zero_count_cache), s->mb2br_xy[s->mb_xy], kind, s->pict_type);
}

bool ff_vive_svmb_code(uint64_t token, uint64_t signed_code, uint64_t *value)
{
    SVQ3Context *s = svmb_context(token);
    uint8_t state[24] = {0};
    vive_ff_load_bits(state, &s->gb_slice);
    bool ok = vive_svq3_mb_residual_golomb(s->gb_slice.buffer, svmb_packet_size(&s->gb_slice), state, sizeof(state),
                                signed_code, value);
    vive_ff_store_bits(&s->gb_slice, state);
    return ok;
}

bool ff_vive_svmb_set_qp(uint64_t token, uint64_t qp)
{
    svmb_context(token)->qscale = (int32_t)qp;
    return true;
}

bool ff_vive_svmb_coeff(uint64_t token, uint64_t slot, uint64_t separate, uint64_t mark,
                        uint64_t first, uint64_t kind, uint64_t *status)
{
    SVQ3Context *s = svmb_context(token);
    int16_t *block = separate ? s->mb_luma_dc[0] : s->mb + 16 * slot;
    if (!vive_svq3_mb_prepare_coeff((uint8_t *)s->mb_luma_dc[0], sizeof(s->mb_luma_dc[0]),
                s->non_zero_count_cache, sizeof(s->non_zero_count_cache), scan8, sizeof(scan8),
                slot, separate, mark))
        return false;
    *status = svq3_decode_block(&s->gb_slice, block, first, kind);
    return true;
}

bool ff_vive_svmb_commit(uint64_t token, uint64_t kind, uint64_t cbp)
{
    SVQ3Context *s = svmb_context(token);
    s->cbp = cbp;
    s->cur_pic->mb_type[s->mb_xy] = kind;
    return true;
}

bool ff_vive_svmb_chroma_mode(uint64_t token)
{
    SVQ3Context *s = svmb_context(token);
    s->chroma_pred_mode = ff_h264_check_intra_pred_mode(s->avctx, s->top_samples_available,
                                                       s->left_samples_available, DC_PRED8x8, 1);
    return true;
}

bool ff_vive_svmb_report(uint64_t token, uint64_t reason, uint64_t value)
{
    AVCodecContext *c = svmb_context(token)->avctx;
    static const char *const residual_errors[] = {
        "error while decoding intra luma dc", "error while decoding block",
        "error while decoding chroma dc block", "error while decoding chroma ac block"
    };
    switch (reason) {
    case 1: av_log(c, AV_LOG_ERROR, "luma prediction:%"PRIu32"\n", (uint32_t)value); break;
    case 2: av_log(c, AV_LOG_ERROR, "weird prediction\n"); break;
    case 3: av_log(c, AV_LOG_ERROR, "cbp_vlc=%"PRIu32"\n", (uint32_t)value); break;
    case 4: av_log(c, AV_LOG_ERROR, "qscale:%d\n", (int32_t)value); break;
    case 9: av_log(c, AV_LOG_ERROR, "ff_h264_check_intra_pred_mode < 0\n"); break;
    default: av_log(c, AV_LOG_ERROR, "%s\n", residual_errors[reason - 5]); break;
    }
    return true;
}

static int ff_vive_svmb_decode(SVQ3Context *s, unsigned int raw)
{
    uint64_t result;
    av_assert0(vive_svq3_macroblock((uintptr_t)s, ff_h264_golomb_to_intra4x4_cbp,
               sizeof(ff_h264_golomb_to_intra4x4_cbp), ff_h264_golomb_to_inter_cbp,
               sizeof(ff_h264_golomb_to_inter_cbp), raw, s->mb_x, s->mb_y, s->pict_type,
               s->adaptive_quant, s->qscale, &result));
    return (int)result;
}
