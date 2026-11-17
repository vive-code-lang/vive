/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Include after the registered motion_est.c to exercise its private refiner. */
#include <stdio.h>
int main(void)
{
    static MPVEncContext s;
    static AVCodecContext av;
    static MECmpContext cmp;
    static uint8_t penalties[3][2*MAX_DMV+1];
    static int16_t f[8][2],b[8][2],bf[8][2],bb[8][2];
    static _Alignas(64) uint8_t planes[3][96*96],scratch[96*32];
    ff_me_cmp_init(&cmp,&av);
    ff_hpeldsp_init(&s.c.hdsp,0);
    ff_qpeldsp_init(&s.c.qdsp);
    s.c.mb_stride = 3; s.f_code = 1; s.b_code = 2;
    s.b_forw_mv_table = f; s.b_back_mv_table = b;
    s.b_bidir_forw_mv_table = bf; s.b_bidir_back_mv_table = bb;
    for (int r = 0; r < 3; r++) {
        for (int i = 0; i < 96*96; i++)
            planes[r][i] = ((i%96+3*r)*(i/96+5*r) + 7*(i/96)) >> 2;
        for (int i = -MAX_DMV; i <= MAX_DMV; i++)
            penalties[r][i+MAX_DMV] = (unsigned)(r*abs(i))%13;
    }
    MotionEstContext *c = &s.me;
    c->avctx = &av; c->mb_cmp[0] = cmp.sad[0]; c->stride = 96; c->mv_penalty = penalties;
    c->scratchpad = scratch; c->src[0][0] = planes[0]+32*96+32;
    c->ref[0][0] = planes[1]+32*96+32; c->ref[2][0] = planes[2]+32*96+32;
    int index = 4;
    for (int q = 0; q < 2; q++) {
        s.c.quarter_sample = q; c->sub_flags = q;
        for (int depth = 0; depth <= 4; depth++) {
            av.bidir_refine = depth;
            for (int i = 0; i < 64; i++) {
                c->xmin = c->ymin = -3; c->xmax = c->ymax = 3;
                c->mb_penalty_factor = i%9;
                f[index][0] = (i%13)-6; f[index][1] = ((i*3)%13)-6;
                b[index][0] = ((i*5)%13)-6; b[index][1] = ((i*7)%13)-6;
                bf[index-1][0] = i%7-3; bf[index-1][1] = i%9-4;
                bb[index-1][0] = i%5-2; bb[index-1][1] = i%11-5;
                int cost = bidir_refine(&s,1,1);
                int32_t row[5] = { cost,bf[index][0],bf[index][1],bb[index][0],bb[index][1] };
                if (fwrite(row,sizeof(row),1,stdout) != 1) return 1;
                for (int y = 0; y < 16; y++)
                    if (fwrite(scratch+y*96,16,1,stdout) != 1) return 1;
            }
        }
    }
}
