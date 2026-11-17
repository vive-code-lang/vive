/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/h264_mvpred.h"
#include "writeback_adapter.h"
#include <stdio.h>

enum { WIDTH = 4, HEIGHT = 3, STRIDE = WIDTH + 1, BLOCKS = WIDTH * HEIGHT * 16 };
typedef struct WritebackPlanes {
    _Alignas(32) int16_t mv[2][BLOCKS][2];
    uint8_t mvd[2][STRIDE * 16][2];
    int8_t refs[2][STRIDE * HEIGHT * 4];
    uint8_t direct[STRIDE * HEIGHT * 4];
} WritebackPlanes;

static uint32_t rng = 0xa5c4e210;
static void random_bytes(void *buf, size_t size)
{
    uint8_t *bytes = buf;
    for (size_t i = 0; i < size; i++) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        bytes[i] = rng;
    }
}

int main(void)
{
    static H264Context h[2];
    static H264SliceContext sl[2];
    static PPS pps;
    static WritebackPlanes planes[2];
    uint32_t rows[STRIDE * HEIGHT];
    unsigned used[2] = {0}, skips = 0, directs = 0;
    for (size_t i = 0; i < FF_ARRAY_ELEMS(rows); i++) rows[i] = 8 * (i % (2 * STRIDE));
    for (unsigned t = 0; t < 4096; t++) {
        /* Include both halves of each reference-list mask and every cache policy. */
        unsigned kind = (t & 15) << 12 | ((t & 16) ? MB_TYPE_SKIP : 0) |
                        ((t & 32) ? MB_TYPE_8x8 : MB_TYPE_16x16) |
                        ((t & 64) ? MB_TYPE_DIRECT2 : 0);
        pps.cabac = !!(t & 128);
        int b_slice = !!(t & 256);
        random_bytes(&planes[0], sizeof(planes[0]));
        planes[1] = planes[0];
        random_bytes(sl[0].ref_cache, sizeof(sl[0].ref_cache));
        random_bytes(sl[0].mv_cache, sizeof(sl[0].mv_cache));
        random_bytes(sl[0].mvd_cache, sizeof(sl[0].mvd_cache));
        random_bytes(sl[0].sub_mb_type, sizeof(sl[0].sub_mb_type));
        sl[0].mb_x = rng % WIDTH; sl[0].mb_y = (rng >> 8) % HEIGHT;
        sl[0].mb_xy = sl[0].mb_x + STRIDE * sl[0].mb_y;
        sl[0].list_count = (rng >> 16) % 3;
        sl[0].slice_type_nos = b_slice ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
        sl[1] = sl[0];
        for (int s = 0; s < 2; s++) {
            h[s].b_stride = 4 * WIDTH;
            h[s].ps.pps = &pps;
            h[s].mb2br_xy = pps.cabac ? rows : NULL;
            h[s].direct_table = pps.cabac && b_slice ? planes[s].direct : NULL;
            for (int l = 0; l < 2; l++) {
                int active = USES_LIST(kind, l);
                h[s].cur_pic.ref_index[l] = active || !l ? planes[s].refs[l] : NULL;
                h[s].cur_pic.motion_val[l] = active ? planes[s].mv[l] : NULL;
                sl[s].mvd_table[l] = active && pps.cabac ? planes[s].mvd[l] : NULL;
            }
        }
        write_back_motion(&h[0], &sl[0], kind);
        ff_vive_avc_write_motion(&h[1], &sl[1], kind);
        if (memcmp(&planes[0], &planes[1], sizeof(planes[0]))) {
            fprintf(stderr, "writeback mismatch at case %u, MB %d, type %#x, cabac %d, B %d\n",
                    t, sl[0].mb_xy, kind, pps.cabac, b_slice);
            return 1;
        }
        for (int l = 0; l < 2; l++) used[l] += !!USES_LIST(kind, l);
        skips += !!IS_SKIP(kind);
        directs += pps.cabac && b_slice && IS_8X8(kind);
    }
    printf("4096 AVC writebacks matched, %u/%u active L0/L1, %u skipped macroblocks "
           "and %u direct-table writes\n", used[0], used[1], skips, directs);
    return 0;
}
