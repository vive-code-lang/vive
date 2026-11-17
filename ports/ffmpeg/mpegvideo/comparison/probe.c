/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include "libavcodec/mpegvideoenc.h"

int main(void)
{
    static MPVEncContext s;
    static AVCodecContext av;
    static MECmpContext cmp;
    static _Alignas(64) uint8_t planes[3][3][96*96], scratch[96*64];
    static uint8_t penalty[2*MAX_DMV+1];
    s.c.width = s.c.height = 80;
    s.c.mb_width = s.c.mb_height = 5;
    s.c.linesize = s.c.uvlinesize = 96;
    s.c.pp_time = 5; s.c.pb_time = 2;
    av.codec_id = s.c.codec_id = AV_CODEC_ID_MPEG4;
    ff_me_cmp_init(&cmp,&av);
    ff_hpeldsp_init(&s.c.hdsp,0);
    ff_qpeldsp_init(&s.c.qdsp);
    for (int r = 0; r < 3; r++)
        for (int p = 0; p < 3; p++)
            for (int i = 0; i < 96*96; i++)
                planes[r][p][i] = (i%96*(i/96+5*r)+i/96+11*p) >> 1;
    MotionEstContext *c = &s.me;
    for (int q = 0; q < 2; q++) {
        av.flags = q ? AV_CODEC_FLAG_QPEL : 0;
        av.me_cmp = av.me_sub_cmp = av.mb_cmp = FF_CMP_SAD | FF_CMP_CHROMA;
        if (ff_me_init(c,&av,&cmp,1) < 0)
            return 1;
        ff_me_init_pic(&s);
        c->temp = scratch;
        c->current_mv_penalty = penalty + MAX_DMV;
        c->xmin = c->ymin = -4; c->xmax = c->ymax = 4;
        for (int p = 0; p < 3; p++) {
            c->src[0][p] = planes[0][p]+32*96+32;
            c->ref[0][p] = planes[1][p]+32*96+32;
            c->ref[2][p] = planes[2][p]+32*96+32;
        }
        for (int i = 0; i < 4; i++) {
            c->direct_basis_mv[i][0] = (i&1)*(16 << q)+i-1;
            c->direct_basis_mv[i][1] = (i>>1)*(16 << q)-2+i;
            c->co_located_mv[i][0] = i-3;
            c->co_located_mv[i][1] = 2-i;
        }
        for (int mode = 0; mode < 4; mode++)
            for (int y = -10; y <= 10; y++)
                for (int x = -10; x <= 10; x++) {
                    c->mb_flags = q | (mode <= 1 ? 4 : mode == 2 ? 2 : 0);
                    s.c.mv_type = mode == 1 ? MV_TYPE_8X8 : MV_TYPE_16X16;
                    int h = mode == 3 && (x&1) ? 8 : 16;
                    int32_t result = ff_get_mb_score(&s,x,y,0,0,0,h,0);
                    if (fwrite(&result,sizeof(result),1,stdout) != 1)
                        return 1;
                }
    }
}
