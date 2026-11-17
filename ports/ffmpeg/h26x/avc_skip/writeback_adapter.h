/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AVC_WRITEBACK_ADAPTER_H
#define FF_VIVE_AVC_WRITEBACK_ADAPTER_H
#include <writeback_api.h>

static inline void ff_vive_avc_write_motion(const H264Context *h, H264SliceContext *sl,
                                           int mb_type)
{
    const size_t xy = sl->mb_xy;
    const size_t first = 4 * ((size_t)sl->mb_x + (size_t)sl->mb_y * h->b_stride);
    for (int list = 0; list < 2; list++) {
        int16_t (*mv)[2] = h->cur_pic.motion_val[list];
        uint8_t *rows[4], *mvd = NULL;
        int8_t *refs = h->cur_pic.ref_index[list];
        const size_t width = mv ? 4 * sizeof(*mv) : 0;
        for (int y = 0; y < 4; y++)
            rows[y] = mv ? (uint8_t *)(mv + first + y * h->b_stride) : NULL;
        if (CABAC(h) && sl->mvd_table[list]) {
            const unsigned row = FMO ? 8 * xy : h->mb2br_xy[xy];
            mvd = (uint8_t *)&sl->mvd_table[list][row];
        }
        vive_avc_write_motion_list(rows[0], width, rows[1], width, rows[2], width, rows[3], width,
            mvd, mvd ? 16 : 0, refs ? (uint8_t *)refs + 4 * xy : NULL, refs ? 4 : 0,
            (const uint8_t *)sl->mv_cache[list], sizeof(sl->mv_cache[list]),
            (const uint8_t *)sl->mvd_cache[list], sizeof(sl->mvd_cache[list]),
            (const uint8_t *)sl->ref_cache[list], sizeof(sl->ref_cache[list]),
            list, (uint32_t)mb_type, CABAC(h));
    }
    vive_avc_write_direct(h->direct_table ? h->direct_table + 4 * xy : NULL, h->direct_table ? 4 : 0,
        (const uint8_t *)sl->sub_mb_type, sizeof(sl->sub_mb_type), (uint32_t)mb_type,
        CABAC(h), sl->slice_type_nos == AV_PICTURE_TYPE_B, HAVE_BIGENDIAN);
}
#endif
