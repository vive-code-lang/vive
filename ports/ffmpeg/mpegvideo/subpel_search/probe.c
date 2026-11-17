/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/mpegvideoenc.h"

int main(void)
{
    static MPVEncContext s;
    static AVCodecContext av;
    static MECmpContext cmp;
    static _Alignas(64) uint8_t planes[5][96*96], temp[96*64];
    static uint8_t penalty[2*MAX_DMV+1];
    for (int i = -MAX_DMV; i <= MAX_DMV; i++)
        penalty[MAX_DMV+i] = (unsigned)(5*abs(i)+3) % 13;
    for (int p = 0; p < 5; p++)
        for (int i = 0; i < 96*96; i++)
            planes[p][i] = (i%96 * (i/96+3*p) + (i/96)*7) >> 2;
    ff_me_cmp_init(&cmp,&av);
    ff_hpeldsp_init(&s.c.hdsp,0);
    ff_qpeldsp_init(&s.c.qdsp);
    s.c.linesize = s.c.uvlinesize = 96;
    s.c.mb_width = s.c.mb_height = 5;
    s.c.width = s.c.height = 80;
    s.c.pp_time = 3; s.c.pb_time = 1;
    MotionEstContext *c = &s.me;
    for (int mode = 0; mode < 8; mode++) {
        av.codec_id = s.c.codec_id = mode == 0 ? AV_CODEC_ID_H261 : AV_CODEC_ID_MPEG4;
        av.flags = mode >= 5 ? AV_CODEC_FLAG_QPEL : 0;
        av.me_cmp = mode == 7 ? FF_CMP_SAD | FF_CMP_CHROMA
                  : mode == 2 || mode == 6 ? FF_CMP_SSE : FF_CMP_SAD;
        av.me_sub_cmp = mode == 3 || mode == 7 ? FF_CMP_SAD | FF_CMP_CHROMA
                      : mode == 4 || mode == 6 ? FF_CMP_SSE : FF_CMP_SAD;
        av.mb_cmp = mode == 3 || mode == 7 ? FF_CMP_SSE | FF_CMP_CHROMA : FF_CMP_SAD;
        if (ff_me_init(c,&av,&cmp,1) < 0)
            return 1;
        ff_me_init_pic(&s);
        c->temp = temp;
        c->current_mv_penalty = penalty+MAX_DMV;
        c->xmin = c->ymin = -8; c->xmax = c->ymax = 8;
        for (int p = 0; p < 3; p++) {
            c->src[0][p] = planes[p]+32*96+32;
            c->ref[0][p] = planes[p+1]+32*96+32;
            c->ref[2][p] = planes[p+2]+32*96+32;
        }
        for (int i = 0; i < 256; i++) {
            int mx = i%17-8, my = (i*7)%17-8;
            int size = (i>>1)&1, h = size || (i & 8) ? 8 : 16;
            int full = 5500 + 143*(i%127);
            av.me_subpel_quality = i%9;
            c->dia_size = i&1 ? 4 : 1;
            c->skip = i%11 == 0;
            c->pred_x = i%7-3; c->pred_y = i%5-2;
            c->penalty_factor = i%7; c->sub_penalty_factor = i%9; c->mb_penalty_factor = (i+3)%8;
            c->map_generation = 0x48000000;
            for (int j = 0; j < 64; j++) {
                c->map[j] = 0;
                c->score_map[j] = i%4 == 0 ? 100 : (unsigned)(i*193+j*1371)%27981;
            }
            if (i&2)
                c->map[((my-1)*8+mx-1)&63] = (my-1)*2048 + mx-1 + c->map_generation;
            int result = c->sub_motion_search(&s,&mx,&my,full,0,0,size,h);
            int score = ff_get_mb_score(&s,mx,my,0,0,0,16,i&1);
            int32_t row[] = { result, mx, my, score };
            if (fwrite(row,sizeof(row),1,stdout) != 1)
                return 1;
        }
    }
}
