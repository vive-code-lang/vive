/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_avc_decode_cache.h"
#include "avc_decode_left_blocks.h"
#include "motion_adapter.h"
#include "libavutil/intreadwrite.h"

/* The picture kind and slice tables both start two guard rows and one
 * column before logical macroblock zero (h264_slice.c and h264dec.c). */
static void fill_decode_neighbors(const H264Context *h, H264SliceContext *sl, int mb_type)
{
    size_t entries = (size_t)h->mb_stride * (h->mb_height + 2);
    uint8_t result[42];

    av_assert0(vive_avc_decode_neighbours(
        (const uint8_t *)h->cur_pic.mb_type_base, entries * sizeof(*h->cur_pic.mb_type_base),
        (const uint8_t *)h->slice_table_base, entries * sizeof(*h->slice_table_base),
        result, sizeof(result), sl->mb_xy, h->mb_stride, MB_FIELD(sl), FRAME_MBAFF(h),
        sl->mb_y & 1, (uint32_t)mb_type, sl->slice_num, HAVE_BIGENDIAN));
    sl->topleft_mb_xy = (int32_t)AV_RL32(result);
    sl->topleft_type = AV_RL32(result + 4);
    sl->top_mb_xy = (int32_t)AV_RL32(result + 8);
    sl->top_type = AV_RL32(result + 12);
    sl->topright_mb_xy = (int32_t)AV_RL32(result + 16);
    sl->topright_type = AV_RL32(result + 20);
    sl->left_mb_xy[LTOP] = (int32_t)AV_RL32(result + 24);
    sl->left_type[LTOP] = AV_RL32(result + 28);
    sl->left_mb_xy[LBOT] = (int32_t)AV_RL32(result + 32);
    sl->left_type[LBOT] = AV_RL32(result + 36);
    sl->left_block = ff_vive_avc_left_blocks[result[40]];
    sl->topleft_partition = (int8_t)result[41];
}

static void fill_decode_caches(const H264Context *h, H264SliceContext *sl, int mb_type)
{
    size_t entries = (size_t)h->mb_stride * (h->mb_height + 1);
    size_t padded = entries + h->mb_stride;
    uint64_t masks, pattern, actions;
    av_assert0(vive_avc_decode_edges(
        (const uint8_t *)h->cur_pic.mb_type_base, padded * sizeof(*h->cur_pic.mb_type_base),
        (const uint8_t *)h->mb2br_xy, entries * sizeof(*h->mb2br_xy),
        (const uint8_t *)sl->intra4x4_pred_mode, 16 * (size_t)h->mb_stride,
        (const uint8_t *)h->non_zero_count, entries * sizeof(*h->non_zero_count),
        (const uint8_t *)h->cbp_table, entries * sizeof(*h->cbp_table), sl->left_block, 32,
        (uint8_t *)sl->intra4x4_pred_mode_cache, sizeof(sl->intra4x4_pred_mode_cache),
        sl->non_zero_count_cache, sizeof(sl->non_zero_count_cache), h->mb_stride, (uint32_t)mb_type,
        (int64_t)sl->top_mb_xy, (int64_t)sl->left_mb_xy[LTOP], (int64_t)sl->left_mb_xy[LBOT],
        (uint32_t)sl->topleft_type, (uint32_t)sl->top_type, (uint32_t)sl->topright_type,
        (uint32_t)sl->left_type[LTOP], (uint32_t)sl->left_type[LBOT],
        h->ps.pps->constrained_intra_pred, CABAC(h), CHROMA(h), h->chroma_y_shift,
        sl->direct_spatial_mv_pred, HAVE_BIGENDIAN, &masks, &pattern, &actions));
    if (actions & 1) {
        sl->topleft_samples_available = (uint16_t)masks;
        sl->top_samples_available = (uint16_t)(masks >> 16);
        sl->left_samples_available = (uint16_t)(masks >> 32);
        sl->topright_samples_available = (uint16_t)(masks >> 48);
    }
    if (actions & 2) {
        sl->top_cbp = (uint16_t)pattern;
        sl->left_cbp = (uint16_t)(pattern >> 16);
    }
    if (actions & 4)
        ff_vive_avc_decode_motion(h, sl, mb_type);
    sl->neighbor_transform_size = actions >> 3;
}
