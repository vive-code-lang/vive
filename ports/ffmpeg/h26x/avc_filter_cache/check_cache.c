/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/h264_slice.c"
#include "avc_filter_cache_adapter.h"
#include <stdio.h>

static unsigned rng = 4817;
static unsigned pick(unsigned count) { rng = 1664525 * rng + 1013904223; return (rng >> 8) % count; }

int main(void)
{
    enum { MB = 96, PAD = 24, VECTORS = 1024 };
    static H264Context h;
    static H264SliceContext base, stock, checked;
    static PPS pps;
    static uint32_t types[MB], origins[MB];
    static uint16_t slices[MB], patterns[MB];
    static int8_t qp[MB], refs[2][MB * 4];
    static uint8_t nz[MB][48];
    static _Alignas(32) int16_t mv[2][VECTORS][2];
    const unsigned shapes[] = {MB_TYPE_INTRA4x4, MB_TYPE_INTRA16x16, MB_TYPE_16x16, MB_TYPE_16x8,
                               MB_TYPE_8x16, MB_TYPE_8x8, MB_TYPE_DIRECT2};
    h.ps.pps = &pps;
    h.mb_stride = 6;
    h.b_stride = 24;
    h.cur_pic.mb_type = types + PAD;
    h.cur_pic.qscale_table = qp + PAD;
    h.non_zero_count = nz + PAD;
    h.slice_table = slices + PAD;
    h.cbp_table = patterns + PAD;
    h.mb2b_xy = origins + PAD;
    for (int list = 0; list < 2; list++) {
        h.cur_pic.ref_index[list] = refs[list] + 4 * PAD;
        h.cur_pic.motion_val[list] = mv[list];
        for (int i = 0; i < MB * 4; i++) refs[list][i] = (int)pick(32) - 2;
        for (int i = 0; i < VECTORS; i++) {
            mv[list][i][0] = pick(32768);
            mv[list][i][1] = pick(32768);
        }
        for (int n = 0; n < MAX_SLICES; n++)
            for (int r = 0; r < 64; r++) h.ref2frm[n][list][r] = pick(256);
    }
    unsigned skips = 0;
    for (int t = 0; t < 4096; t++) {
        for (int m = 0; m < MB; m++) {
            types[m] = shapes[pick(7)] | (pick(4) << 12) | (pick(4) << 14) |
                       (pick(2) ? MB_TYPE_8x8DCT : 0) | (pick(2) ? MB_TYPE_INTERLACED : 0);
            origins[m] = 4 * (m % 16);
            qp[m] = pick(52);
            slices[m] = pick(5) ? pick(8) : UINT16_MAX;
            patterns[m] = pick(65536);
            for (int i = 0; i < 16; i++) nz[m][i] = pick(6);
        }
        base.mb_x = pick(5);
        base.mb_y = pick(5);
        base.mb_xy = base.mb_x + base.mb_y*h.mb_stride;
        int kind = h.cur_pic.mb_type[base.mb_xy];
        h.mb_aff_frame = pick(2);
        base.mb_field_decoding_flag = !!IS_INTERLACED(kind);
        base.mb_mbaff = h.mb_aff_frame && base.mb_field_decoding_flag;
        base.list_count = 1 + pick(2);
        base.slice_num = pick(8);
        base.deblocking_filter = 1 + pick(2);
        base.qp_thresh = (int)pick(70) - 8;
        pps.cabac = pick(2);
        pps.transform_8x8_mode = pick(2);
        memset(base.non_zero_count_cache, 0x75, sizeof(base.non_zero_count_cache));
        memset(base.ref_cache, 0x67, sizeof(base.ref_cache));
        memset(base.mv_cache, 0x48, sizeof(base.mv_cache));
        stock = checked = base;
        int a = fill_filter_caches(&h, &stock, kind);
        int b = ff_vive_fill_filter_caches(&h, &checked, kind);
        if (a != b || memcmp(&stock, &checked, sizeof(stock))) {
            fprintf(stderr,"cache mismatch at %d, MB %d (%#x), skip %d/%d\n", t, base.mb_xy, kind, a, b);
            return 1;
        }
        skips += a;
    }
    printf("4096 deblock cache and slice-state comparisons match; %u QP skips\n", skips);
    return 0;
}
