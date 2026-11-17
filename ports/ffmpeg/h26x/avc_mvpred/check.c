/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the original inlined predictors with their native Surface adapters. */
#include "config.h"
#include "libavutil/internal.h"
#define pred_motion stock_motion
#define pred_16x8_motion stock_horizontal
#define pred_8x16_motion stock_vertical
#define pred_pskip_motion stock_skip
#include <libavcodec/h264_cavlc.c>
#undef pred_motion
#undef pred_16x8_motion
#undef pred_8x16_motion
#undef pred_pskip_motion
#include "avc_mvpred_adapter.h"
#include <stdio.h>

enum { W = 8, H = 6, STRIDE = W + 1, MBS = STRIDE*H, VS = (W*4 + 1)*4*H };
static H264Context h;
static H264SliceContext stock, checked;
static uint32_t map[MBS + STRIDE], types[MBS];
static int16_t vectors[2][VS][2];
static int8_t refs[2][MBS*4];
static unsigned seed = 80261;

static unsigned next(unsigned range)
{
    seed = seed * 1664525 + 1013904223;
    return (seed >> 9) % range;
}

static int kind(void)
{
    static const int modes[] = { 0, MB_TYPE_INTRA4x4, MB_TYPE_P0L0, MB_TYPE_P0L1,
                                 MB_TYPE_P0L0 | MB_TYPE_P1L1 };
    int mode = modes[next(5)];
    return mode && next(2) ? mode | MB_TYPE_INTERLACED : mode;
}

static int reference(void)
{
    static const int values[] = { -2,-1,0,0,0,1,2,3 };
    return values[next(8)];
}

int main(void)
{
    h.mb_width = W;
    h.mb_height = H;
    h.mb_stride = STRIDE;
    h.b_stride = W*4;
    h.mb2b_xy = map;
    h.cur_pic_ptr = &h.cur_pic;
    h.cur_pic.mb_type = types;
    for (int list = 0; list < 2; list++) {
        h.cur_pic.ref_index[list] = refs[list];
        h.cur_pic.motion_val[list] = vectors[list];
        for (int i = 0; i < VS; i++)
            for (int k = 0; k < 2; k++)
                vectors[list][i][k] = next(65536);
    }
    for (int i = 0; i < MBS; i++)
        map[i] = i%STRIDE*4 + i/STRIDE*4*h.b_stride;

    unsigned runs[4] = {0}, adjusted = 0, skipped_zero = 0;
    for (int t = 0; t < 32768; t++) {
        uint8_t left[] = {next(4),0,0,0};
        stock.left_block = left;
        stock.mb_y = next(H);
        stock.left_mb_xy[LTOP] = 12;
        stock.left_mb_xy[LBOT] = 21;
        stock.top_mb_xy = 13;
        stock.topright_mb_xy = 14;
        stock.topleft_mb_xy = 11;
        stock.topleft_partition = next(4);
        h.mb_aff_frame = !!(t & 8);
        stock.mb_field_decoding_flag = !!(t & 4);
        stock.left_type[LTOP] = kind();
        stock.top_type = kind();
        stock.topright_type = kind();
        stock.topleft_type = kind();
        for (int i = 0; i < MBS; i++) {
            types[i] = kind();
            for (int l = 0; l < 2; l++)
                for (int r = 0; r < 4; r++) refs[l][4*i+r] = reference();
        }
        for (int l = 0; l < 2; l++)
            for (int i = 0; i < sizeof(stock.ref_cache[l]); i++) {
                stock.ref_cache[l][i] = reference();
                stock.mv_cache[l][i][0] = next(65536);
                stock.mv_cache[l][i][1] = next(65536);
            }
        int part = t % 4, list = next(2), ref = reference(), width = 1 << next(3);
        int n = part == 1 ? 8 * next(2) : part == 2 ? 4 * next(2) : next(16);
        if (part == 0 && (t & 16)) {
            static const int left_column[] = {2,8,10};
            n = left_column[next(3)];
            int slot = scan8[n];
            stock.ref_cache[list][slot - 8 + width] = PART_NOT_AVAILABLE;
            stock.ref_cache[list][11] = 0;
            adjusted += FRAME_MBAFF(&h) && MB_FIELD(&stock) != !!IS_INTERLACED(stock.left_type[LTOP]);
        }
        checked = stock;
        int x = 0, y = 0, xx = 0, yy = 0;
        if (part == 0) {
            stock_motion(&h, &stock, n, width, list, ref, &x, &y);
            pred_motion(&h, &checked, n, width, list, ref, &xx, &yy);
        } else if (part == 1) {
            stock_horizontal(&h, &stock, n, list, ref, &x, &y);
            pred_16x8_motion(&h, &checked, n, list, ref, &xx, &yy);
        } else if (part == 2) {
            stock_vertical(&h, &stock, n, list, ref, &x, &y);
            pred_8x16_motion(&h, &checked, n, list, ref, &xx, &yy);
        } else {
            stock_skip(&h, &stock);
            ff_vive_predict_skip(&h, &checked);
            skipped_zero += !AV_RN32A(stock.mv_cache[0][scan8[0]]);
        }
        runs[part]++;
        if (x != xx || y != yy || memcmp(stock.mv_cache, checked.mv_cache, sizeof(stock.mv_cache)) ||
            memcmp(stock.ref_cache, checked.ref_cache, sizeof(stock.ref_cache))) {
            fprintf(stderr, "case %d prediction %d block %d width %d slot %d ref %d "
                    "frame_field %d/%d: (%d,%d) != (%d,%d)\n",
                    t, part, n, width, scan8[n], ref, FRAME_MBAFF(&h), MB_FIELD(&stock), x,y,xx,yy);
            return 1;
        }
    }
    printf("AVC predictors: %u general, %u horizontal, %u vertical, %u P-skip; "
           "%u targeted mixed-field lookups, %u zero P-skip outputs\n",
           runs[0], runs[1], runs[2], runs[3], adjusted, skipped_zero);
    return 0;
}
