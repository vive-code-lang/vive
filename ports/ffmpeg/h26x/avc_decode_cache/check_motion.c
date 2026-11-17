/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/h264_mvpred.h"
#include "motion_adapter.h"
#include <stdio.h>

static uint32_t state = 0xc9942b61;
static uint32_t draw(void)
{
    state ^= state << 13;
    state ^= state >> 17;
    return state ^= state << 5;
}

static int block_type(void)
{
    static const unsigned shapes[] = { MB_TYPE_INTRA4x4, MB_TYPE_INTRA16x16,
        MB_TYPE_16x16, MB_TYPE_8x16, MB_TYPE_16x8, MB_TYPE_8x8, MB_TYPE_DIRECT2,
        MB_TYPE_SKIP | MB_TYPE_16x16, MB_TYPE_DIRECT2 | MB_TYPE_8x8 };
    return shapes[draw() % FF_ARRAY_ELEMS(shapes)] | (draw() & 0xf080);
}

int main(void)
{
    enum { WIDTH = 5, HEIGHT = 6, STRIDE = WIDTH + 1, BSTRIDE = WIDTH * 4,
           MBS = STRIDE * (HEIGHT + 1), BLOCKS = BSTRIDE * HEIGHT * 4 };
    static H264Context h;
    static H264SliceContext initial, stock, checked;
    static SPS sps;
    static PPS pps;
    static uint32_t types[MBS], origins[MBS], rows[MBS];
    static uint16_t slices[MBS], cbp[MBS];
    static uint8_t nnz[MBS][48], flags[MBS * 4], mvd[2][16 * STRIDE][2];
    static int8_t refs[2][STRIDE * HEIGHT * 4], modes[16 * STRIDE];
    static int16_t mv[2][BLOCKS][2];
    unsigned field = 0, frame = 0, direct = 0;

    h.mb_width = WIDTH; h.mb_height = HEIGHT; h.mb_stride = STRIDE; h.b_stride = BSTRIDE;
    h.ps.sps = &sps; h.ps.pps = &pps; h.chroma_y_shift = 1; sps.chroma_format_idc = 1;
    h.cur_pic.mb_type = types; h.mb2b_xy = origins; h.mb2br_xy = rows;
    h.slice_table = slices; h.cbp_table = cbp; h.non_zero_count = nnz; h.direct_table = flags;
    initial.intra4x4_pred_mode = modes;
    for (int mb = 0; mb < MBS; mb++) {
        origins[mb] = 4 * (mb % STRIDE) + 4 * (mb / STRIDE) * BSTRIDE;
        rows[mb] = 8 * (mb % (2 * STRIDE));
    }
    for (int l = 0; l < 2; l++) {
        h.cur_pic.ref_index[l] = refs[l]; h.cur_pic.motion_val[l] = mv[l];
        initial.mvd_table[l] = mvd[l];
        for (int i = 0; i < BLOCKS; i++) {
            mv[l][i][0] = draw(); mv[l][i][1] = draw();
        }
        for (unsigned i = 0; i < sizeof(refs[l]); i++) refs[l][i] = draw() % 40 - 3;
        for (unsigned i = 0; i < sizeof(mvd[l]); i++) ((uint8_t *)mvd[l])[i] = draw();
    }
    for (unsigned i = 0; i < sizeof(flags); i++) flags[i] = draw();
    for (int t = 0; t < 16384; t++) {
        for (int mb = 0; mb < MBS; mb++) {
            types[mb] = block_type(); slices[mb] = draw() % 7 != 0;
        }
        initial.mb_x = 1 + draw() % 3; initial.mb_y = 2 + draw() % 3;
        initial.mb_xy = initial.mb_x + initial.mb_y * STRIDE;
        int kind = types[initial.mb_xy];
        initial.mb_field_decoding_flag = !!IS_INTERLACED(kind);
        initial.direct_spatial_mv_pred = draw() & 1;
        initial.list_count = t % 37 ? 1 + (draw() & 1) : 0;
        initial.slice_num = 1;
        initial.slice_type_nos = draw() & 1 ? AV_PICTURE_TYPE_P : AV_PICTURE_TYPE_B;
        h.mb_aff_frame = draw() & 1; pps.cabac = draw() & 1;
        fill_decode_neighbors(&h, &initial, kind);
        /* Untouched corners and unused lists can contain a previous prediction. */
        for (unsigned i = 0; i < sizeof(initial.ref_cache); i++) ((uint8_t *)initial.ref_cache)[i] = draw();
        for (unsigned i = 0; i < sizeof(initial.mv_cache); i++) ((uint8_t *)initial.mv_cache)[i] = draw();
        for (unsigned i = 0; i < sizeof(initial.mvd_cache); i++) ((uint8_t *)initial.mvd_cache)[i] = draw();
        for (unsigned i = 0; i < sizeof(initial.direct_cache); i++) initial.direct_cache[i] = draw();
        stock = checked = initial;
        fill_decode_caches(&h, &stock, kind);
        ff_vive_avc_decode_motion(&h, &checked, kind);
#define DIFFER(member) memcmp(&stock.member, &checked.member, sizeof(stock.member))
        if (DIFFER(ref_cache) || DIFFER(mv_cache) || DIFFER(mvd_cache) || DIFFER(direct_cache)) {
            fprintf(stderr, "case %d mb %d type %#x CABAC %d MBAFF %d list count %d: "
                    "ref %d mv %d mvd %d direct %d\n", t, initial.mb_xy, kind, pps.cabac,
                    h.mb_aff_frame, initial.list_count, DIFFER(ref_cache), DIFFER(mv_cache),
                    DIFFER(mvd_cache), DIFFER(direct_cache));
            return 1;
        }
        if (h.mb_aff_frame && initial.mb_field_decoding_flag) field++;
        if (h.mb_aff_frame && !initial.mb_field_decoding_flag) frame++;
        direct += !!memcmp(stock.direct_cache, initial.direct_cache, sizeof(stock.direct_cache));
    }
    printf("16384 AVC inter cache comparisons, %u field and %u frame MBAFF inputs, "
           "%u direct cache updates\n", field, frame, direct);
    return 0;
}
