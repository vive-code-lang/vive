/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavutil/internal.h"
#define ff_h264_direct_dist_scale_factor stock_distances
#define ff_h264_direct_ref_list_init stock_lists
#define ff_h264_pred_direct_motion stock_motion
#include "libavcodec/h264_direct.c"
#undef ff_h264_direct_dist_scale_factor
#undef ff_h264_direct_ref_list_init
#undef ff_h264_pred_direct_motion
void ff_h264_direct_dist_scale_factor(const H264Context *, H264SliceContext *);
void ff_h264_direct_ref_list_init(const H264Context *, H264SliceContext *);
void ff_h264_pred_direct_motion(const H264Context *, H264SliceContext *, int *);
#include "avc_direct_adapter.h"
#include <stdio.h>

static uint32_t seed = 264;
static uint32_t next(void)
{
    seed = seed * 1664525U + 1013904223U;
    return seed >> 8;
}

static H264Context h[2];
static H264SliceContext sl[2];
static H264Picture curr[2], col, refs[2][48];
static SPS sps;
static AVCodecContext codec;
static uint32_t mbtype[64], mb2block[64];
static int16_t vectors[2][2048][2];
static int8_t refindex[2][256];

static void geometry(unsigned i)
{
    col.mb_type = mbtype;
    for (int j = 0; j < 2; ++j) {
        col.motion_val[j] = vectors[j];
        col.ref_index[j] = refindex[j];
    }
    for (unsigned j = 0; j < 64; ++j)
        mb2block[j] = 4 * (j % 8) + 128 * (j / 8);
    sps.direct_8x8_inference_flag = i % 3 != 0;
    for (unsigned a = 0; a < 2; a++) {
        h[a].avctx = &codec;
        h[a].mb_width = h[a].mb_height = h[a].mb_stride = 8;
        h[a].b_stride = 32;
        h[a].mb2b_xy = mb2block;
        h[a].ps.sps = &sps;
        h[a].cur_pic_ptr = &curr[a];
        h[a].x264_build = i % 4 == 0 ? -1 : 32 + (i % 3);
        h[a].mb_aff_frame = (i >> 1) & 1;
        h[a].setup_finished = !!(i & 8);
        h[a].current_slice = i % 3;
        h[a].picture_structure = 1 + i % 3;
        sl[a].h264 = &h[a];
        sl[a].mb_x = 2; sl[a].mb_y = 2 + (i & 1);
        sl[a].mb_xy = sl[a].mb_x + 8 * sl[a].mb_y;
    }
}

static int state_equal(void)
{
    H264SliceContext *a = &sl[0], *b = &sl[1];
    return a->col_parity == b->col_parity && a->col_fieldoff == b->col_fieldoff &&
           !memcmp(a->dist_scale_factor, b->dist_scale_factor, sizeof(a->dist_scale_factor)) &&
           !memcmp(a->dist_scale_factor_field, b->dist_scale_factor_field, sizeof(a->dist_scale_factor_field)) &&
           !memcmp(a->map_col_to_list0, b->map_col_to_list0, sizeof(a->map_col_to_list0)) &&
           !memcmp(a->map_col_to_list0_field, b->map_col_to_list0_field, sizeof(a->map_col_to_list0_field)) &&
           curr[0].mbaff == curr[1].mbaff &&
           !memcmp(curr[0].ref_count, curr[1].ref_count, sizeof(curr[0].ref_count)) &&
           !memcmp(curr[0].ref_poc, curr[1].ref_poc, sizeof(curr[0].ref_poc));
}

static void reference_inputs(unsigned i)
{
    int list_count = i % 5 == 0 ? 1 : 2;
    memset(curr, 0, sizeof(curr));
    curr[0].mbaff = h[0].mb_aff_frame;
    curr[0].poc = (int)next() - 0x400000;
    for (int f = 0; f < 2; ++f) {
        col.field_poc[f] = i % 17 == 0 ? INT_MAX : (int)next() - 0x400000;
        curr[0].field_poc[f] = (int)next();
        for (int l = 0; l < 2; ++l) {
            col.ref_count[f][l] = next() % 17;
            for (int k = 0; k < 32; ++k)
                col.ref_poc[f][l][k] = (next() % 6) * 4 + next() % 3 + 1;
        }
    }
    curr[1] = curr[0];
    for (int l = 0; l < 2; ++l) {
        sl[0].ref_count[l] = next() % 17;
        for (int k = 0; k < 48; k++) {
            refs[l][k].frame_num = next() % 6;
            refs[l][k].long_ref = i % 7 == 0;
            sl[0].ref_list[l][k].parent = &refs[l][k];
            sl[0].ref_list[l][k].reference = 1 + next() % 3;
            sl[0].ref_list[l][k].poc = (i % 23 == 0) ? (k % 2 ? INT_MIN : INT_MAX) : (int)next() - 0x400000;
        }
    }
    col.frame_num = 2;
    col.mbaff = (i >> 2) & 1;
    sl[0].list_count = list_count;
    sl[0].slice_type_nos = (i % 7) ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
    sl[0].ref_list[1][0].parent = &col;
    sl[0].direct_spatial_mv_pred = i % 5 == 0;
    sl[0].col_parity = i & 1;
    sl[0].col_fieldoff = 3;
    memset(sl[0].map_col_to_list0, 0xa6, sizeof(sl[0].map_col_to_list0));
    memset(sl[0].map_col_to_list0_field, 0x5a, sizeof(sl[0].map_col_to_list0_field));
    memset(sl[0].dist_scale_factor, 0x78, sizeof(sl[0].dist_scale_factor));
    memset(sl[0].dist_scale_factor_field, 0xf1, sizeof(sl[0].dist_scale_factor_field));
    sl[1] = sl[0];
    sl[1].h264 = &h[1];
}

static void motion_inputs(unsigned i)
{
    const unsigned modes[] = {MB_TYPE_INTRA4x4, MB_TYPE_INTRA_PCM, MB_TYPE_16x16, MB_TYPE_16x8,
                              MB_TYPE_8x16, MB_TYPE_8x8};
    for (unsigned n = 0; n < 64; n++)
        mbtype[n] = modes[next() % 6] | (next() & 1 ? MB_TYPE_INTERLACED : 0);
    /* Do not generate inter-field configurations forbidden by H.264. */
    if (!sps.direct_8x8_inference_flag) {
        for (unsigned n = 0; n < 64; n++)
            mbtype[n] = (mbtype[n] & ~MB_TYPE_INTERLACED) | ((i & 4) ? MB_TYPE_INTERLACED : 0);
    }
    col.long_ref = i % 5 == 0;
    col.field_picture = (i >> 3) & 1;
    col.mbaff = (i >> 4) & 1;
    for (unsigned n = 0; n < 256; n++) {
        refindex[0][n] = (int)(next() % 5) - 1;
        refindex[1][n] = next() % 4;
    }
    for (unsigned l = 0; l < 2; l++) {
        for (unsigned n = 0; n < 2048; n++) {
            vectors[l][n][0] = i % 11 == 0 ? (int16_t)next() : (int)(next() % 5) - 2;
            vectors[l][n][1] = i % 11 == 0 ? (int16_t)next() : (int)(next() % 5) - 2;
        }
        for (unsigned c = 0; c < 40; c++) {
            sl[0].ref_cache[l][c] = (int)(next() % 8) - 2;
            sl[0].mv_cache[l][c][0] = i % 13 == 0 ? 0 : (int16_t)next();
            sl[0].mv_cache[l][c][1] = i % 13 == 0 ? 0 : (int16_t)next();
        }
        for (unsigned k = 0; k < 48; k++) {
            sl[0].map_col_to_list0[l][k] = next() % 16;
            for (unsigned f = 0; f < 2; f++)
                sl[0].map_col_to_list0_field[f][l][k] = next() % 16;
        }
    }
    for (unsigned j = 0; j < 4; j++)
        sl[0].sub_mb_type[j] = next() & 1 ? MB_TYPE_DIRECT2 : MB_TYPE_8x8;
    for (unsigned j = 0; j < 32; j++) {
        sl[0].dist_scale_factor[j] = (int)(next() % 2048) - 1024;
        for (unsigned f = 0; f < 2; f++)
            sl[0].dist_scale_factor_field[f][j] = (int)(next() % 2048) - 1024;
    }
    sl[0].direct_spatial_mv_pred = i & 1;
    sl[0].col_fieldoff = (int)(i % 3) - 1;
    sl[0].col_parity = (i >> 1) & 1;
    sl[0].ref_count[0] = sl[0].ref_count[1] = 16;
    sl[0].ref_list[1][0].reference = 1 + i % 3;
    sl[0].ref_list[1][0].parent = &col;
    sl[1] = sl[0];
    sl[1].h264 = &h[1];
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned i = 0; i < 12000; i++) {
        geometry(i);
        reference_inputs(i);
        stock_distances(&h[0], &sl[0]);
        ff_h264_direct_dist_scale_factor(&h[1], &sl[1]);
        stock_lists(&h[0], &sl[0]);
        ff_h264_direct_ref_list_init(&h[1], &sl[1]);
        if (!state_equal()) {
            fprintf(stderr, "reference maps/scales differ in case %u\n", i);
            return 1;
        }
        motion_inputs(i);
        int a = MB_TYPE_DIRECT2 | MB_TYPE_L0L1 | ((i & 4) ? MB_TYPE_INTERLACED : 0)
                | ((i & 2) ? MB_TYPE_8x8 : 0);
        int b = a;
        stock_motion(&h[0], &sl[0], &a);
        ff_h264_pred_direct_motion(&h[1], &sl[1], &b);
        if (a != b || memcmp(sl[0].sub_mb_type,sl[1].sub_mb_type,sizeof(sl[0].sub_mb_type)) ||
            memcmp(sl[0].mv_cache,sl[1].mv_cache,sizeof(sl[0].mv_cache)) ||
            memcmp(sl[0].ref_cache,sl[1].ref_cache,sizeof(sl[0].ref_cache))) {
            fprintf(stderr, "motion mismatch case %u spatial %u type %x/%x\n", i, i&1, a, b);
            for (int l=0;l<2;l++) for (int n=0;n<40;n++)
                if (memcmp(sl[0].mv_cache[l][n], sl[1].mv_cache[l][n], 4) ||
                    sl[0].ref_cache[l][n] != sl[1].ref_cache[l][n])
                    fprintf(stderr, "list%d cell%d refs %d/%d mvs (%d,%d)/(%d,%d)\n", l,n,
                          sl[0].ref_cache[l][n],sl[1].ref_cache[l][n], sl[0].mv_cache[l][n][0],
                          sl[0].mv_cache[l][n][1],sl[1].mv_cache[l][n][0],sl[1].mv_cache[l][n][1]);
            return 1;
        }
    }
    puts("12000 reference-map and distance-factor states, 6000 spatial and 6000 temporal macroblocks match stock");
    return 0;
}
