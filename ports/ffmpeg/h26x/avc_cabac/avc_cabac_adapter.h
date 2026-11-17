/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_CABAC_LOCAL
#include VIVE_AVC_CABAC_LOCAL
#else
#include <avc_cabac.h>
#endif

void ff_h264_init_cabac_states(const H264Context *h, H264SliceContext *sl)
{
    vive_avc_cabac_init(sl->cabac_state, sizeof(sl->cabac_state),
                        sl->slice_type_nos == AV_PICTURE_TYPE_I, sl->cabac_init_idc,
                        sl->qscale, h->ps.sps->bit_depth_luma);
}

#include "avc_cabac_input.h"
#include "libavutil/avassert.h"

typedef struct AVCBinResult {
    FFCabacView input;
    uint64_t low, range, consumed, value;
} AVCBinResult;

#define AVC_INPUT(sl, io) (io).input.data, (io).input.size, (sl)->cabac_state, sizeof((sl)->cabac_state), \
                          (uint32_t)(sl)->cabac.low, (sl)->cabac.range, (io).input.end, ff_vive_cabac_read_mode()
#define AVC_OUTPUT(io) &(io).low, &(io).range, &(io).consumed, &(io).value

static inline int avc_cabac_result(H264SliceContext *sl, AVCBinResult *io)
{
    ff_vive_cabac_advance(&sl->cabac, io->low, io->range, io->consumed);
    return (int)io->value;
}

static int decode_cabac_field_decoding_flag(const H264Context *h, H264SliceContext *sl)
{
    int above = sl->mb_xy - 2 * h->mb_stride;
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    av_assert0(vive_avc_cabac_field(AVC_INPUT(sl, io), sl->mb_field_decoding_flag, sl->mb_x,
                                   h->cur_pic.mb_type[above], h->slice_table[above],
                                   sl->slice_num, AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

static int decode_cabac_intra_mb_type(H264SliceContext *sl, int base, int intra)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    av_assert0(vive_avc_cabac_intra_type(AVC_INPUT(sl, io), base, intra, sl->left_type[LTOP],
                                        sl->top_type, sl->cabac.bytestream - sl->cabac.bytestream_start,
                                        AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

bool ff_vive_avc_cabac_slice(uint64_t picture, uint64_t address, uint64_t *slice)
{
    const H264Context *h = (const H264Context *)(uintptr_t)picture;
    *slice = h->slice_table[(int)address];
    return true;
}

bool ff_vive_avc_cabac_type(uint64_t picture, uint64_t address, uint64_t *type)
{
    const H264Context *h = (const H264Context *)(uintptr_t)picture;
    *type = h->cur_pic.mb_type[(int)address];
    return true;
}

static int decode_cabac_mb_skip(const H264Context *h, H264SliceContext *sl, int x, int y)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    av_assert0(vive_avc_cabac_skip(AVC_INPUT(sl, io), (uintptr_t)h, x, y, sl->mb_xy,
                                  h->mb_stride, FRAME_MBAFF(h), MB_FIELD(sl), FIELD_PICTURE(h),
                                  sl->slice_num, sl->slice_type_nos == AV_PICTURE_TYPE_B,
                                  AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

static int decode_cabac_mb_intra4x4_pred_mode(H264SliceContext *sl, int prediction)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    av_assert0(vive_avc_cabac_intra4(AVC_INPUT(sl, io), prediction, AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

static int decode_cabac_mb_chroma_pre_mode(const H264Context *h, H264SliceContext *sl)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    unsigned left = sl->left_type[LTOP] ? h->chroma_pred_mode_table[sl->left_mb_xy[0]] : 0;
    unsigned top = sl->top_type ? h->chroma_pred_mode_table[sl->top_mb_xy] : 0;
    av_assert0(vive_avc_cabac_chroma_mode(AVC_INPUT(sl, io), left, top, AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

static int decode_cabac_mb_cbp_luma(H264SliceContext *sl)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    av_assert0(vive_avc_cabac_luma_pattern(AVC_INPUT(sl, io), sl->left_cbp, sl->top_cbp, AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

static int decode_cabac_mb_cbp_chroma(H264SliceContext *sl)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    av_assert0(vive_avc_cabac_chroma_pattern(AVC_INPUT(sl, io), sl->left_cbp, sl->top_cbp, AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

static int decode_cabac_p_mb_sub_type(H264SliceContext *sl)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    av_assert0(vive_avc_cabac_p_sub(AVC_INPUT(sl, io), AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

static int decode_cabac_b_mb_sub_type(H264SliceContext *sl)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    av_assert0(vive_avc_cabac_b_sub(AVC_INPUT(sl, io), AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

static int decode_cabac_mb_ref(H264SliceContext *sl, int list, int n)
{
    int slot = scan8[n];
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    av_assert0(vive_avc_cabac_ref(AVC_INPUT(sl, io), (uint8_t)sl->ref_cache[list][slot - 1],
                                 (uint8_t)sl->ref_cache[list][slot - 8], sl->direct_cache[slot - 1],
                                 sl->direct_cache[slot - 8], sl->slice_type_nos == AV_PICTURE_TYPE_B,
                                 AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

static int decode_cabac_mb_mvd(H264SliceContext *sl, int base, int neighbors, int *absolute)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    uint64_t magnitude;
    av_assert0(vive_avc_cabac_mvd(AVC_INPUT(sl, io), base, neighbors, AVC_OUTPUT(io), &magnitude));
    int value = avc_cabac_result(sl, &io);
    if (value == INT_MIN)
        av_log(sl->h264->avctx, AV_LOG_ERROR, "overflow in decode_cabac_mb_mvd\n");
    else
        *absolute = magnitude;
    return value;
}
