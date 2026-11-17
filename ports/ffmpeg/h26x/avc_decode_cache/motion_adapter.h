/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AVC_DECODE_MOTION_ADAPTER_H
#define FF_VIVE_AVC_DECODE_MOTION_ADAPTER_H
#include <motion_api.h>

static inline void ff_vive_avc_decode_motion(const H264Context *h, H264SliceContext *sl, int mb_type)
{
    const uint32_t neighbors[][2] = {
        { sl->top_type, sl->top_mb_xy },
        { sl->left_type[LTOP], sl->left_mb_xy[LTOP] },
        { sl->left_type[LBOT], sl->left_mb_xy[LBOT] },
        { sl->topright_type, sl->topright_mb_xy },
        { sl->topleft_type, sl->topleft_mb_xy },
    };
    const size_t picture = (size_t)h->mb_stride * h->mb_height;
    const size_t table = picture + h->mb_stride;
    const size_t vectors = (size_t)h->b_stride * h->mb_height * 4;
    /* Every slice's MVD pointer starts at its own pair of macroblock rows. */
    const size_t deltas = (size_t)h->mb_stride * 16;
    for (int list = 0; list < sl->list_count; list++) {
        const int8_t *ref = h->cur_pic.ref_index[list];
        const int16_t (*mv)[2] = h->cur_pic.motion_val[list];
        const uint8_t (*mvd)[2] = sl->mvd_table[list];
        vive_avc_decode_motion_list((uint8_t *)sl->ref_cache[list], sizeof(sl->ref_cache[list]),
            (uint8_t *)sl->mv_cache[list], sizeof(sl->mv_cache[list]),
            (uint8_t *)sl->mvd_cache[list], sizeof(sl->mvd_cache[list]),
            sl->direct_cache, sizeof(sl->direct_cache), (const uint8_t *)neighbors, sizeof(neighbors),
            sl->left_block, sl->left_block ? 4 : 0,
            (const uint8_t *)h->mb2b_xy, h->mb2b_xy ? table * sizeof(*h->mb2b_xy) : 0,
            (const uint8_t *)h->mb2br_xy, h->mb2br_xy ? table * sizeof(*h->mb2br_xy) : 0,
            (const uint8_t *)ref, ref ? picture * 4 : 0,
            (const uint8_t *)mv, mv ? vectors * sizeof(*mv) : 0,
            (const uint8_t *)mvd, mvd ? deltas * sizeof(*mvd) : 0,
            h->direct_table, h->direct_table ? table * 4 : 0,
            list, (uint32_t)mb_type, h->b_stride, (uint32_t)sl->topleft_partition,
            sl->direct_spatial_mv_pred, CABAC(h), sl->slice_type_nos == AV_PICTURE_TYPE_B,
            FRAME_MBAFF(h), MB_FIELD(sl), HAVE_BIGENDIAN);
    }
}
#endif
