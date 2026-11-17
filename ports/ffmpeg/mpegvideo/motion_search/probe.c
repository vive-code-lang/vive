/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/mpegvideoenc.h"

/* Repeated plateaus exercise direction and unstable-sort tie ordering. */
static int distance(MPVEncContext *s, const uint8_t *a, const uint8_t *b,
                    ptrdiff_t stride, int h)
{
    int score = 0;
    for (int y = 0; y < h; y += 2)
        for (int x = 0; x < 16; x += 2)
            score += abs(a[y*stride+x] - b[y*stride+x]);
    return score / 8;
}

static int pre_distance(MPVEncContext *s, const uint8_t *a, const uint8_t *b,
                        ptrdiff_t stride, int h)
{
    return distance(s, a, b, stride, h) / 16;
}

int main(void)
{
    static MPVEncContext s;
    static AVCodecContext av;
    static uint8_t a[96*96], b[96*96], penalty[2*MAX_DMV+1];
    static int16_t previous[16*16][2];
    const int modes[] = {-64,-7,-2,-1,0,1,2,5,256,257,260,263,513,516,519,769,780,1025,1032};
    for (int i = -MAX_DMV; i <= MAX_DMV; i++)
        penalty[MAX_DMV+i] = (unsigned)(3*abs(i)) % 11;
    for (int i = 0; i < 96*96; i++) {
        int x = i%96, y = i/96;
        a[i] = (x/3 + y/4) % 23;
        b[i] = (x/3 + (y+2)/4) % 23;
    }
    MotionEstContext *c = &s.me;
    c->avctx = &av;
    c->me_cmp[0] = c->me_cmp[1] = distance;
    c->me_pre_cmp[0] = c->me_pre_cmp[1] = pre_distance;
    c->stride = 96;
    c->src[0][0] = a+30*96+30;
    c->ref[0][0] = b+30*96+30;
    c->current_mv_penalty = penalty+MAX_DMV;
    av.last_predictor_count = 2;
    s.c.mb_width = 6; s.c.mb_height = s.c.end_mb_y = 5; s.c.mb_stride = 9;
    for (int i = 0; i < 256; i++) {
        previous[i][0] = i%29-14;
        previous[i][1] = (3*i)%25-12;
    }
    for (unsigned mode = 0; mode < sizeof(modes)/sizeof(*modes); mode++) {
        c->dia_size = modes[mode];
        for (int iter = 0; iter < 64; iter++) {
            int P[10][2], mx = 0, my = 0;
            c->skip = 0; c->map_generation = iter%3 ? 0x10000000 : 0xffc00000;
            c->flags = iter & 1; c->pre_pass = !!(iter & 2);
            c->penalty_factor = iter%5; c->pre_penalty_factor = (iter+2)%5;
            c->pred_x = iter%7-3; c->pred_y = iter%5-2;
            c->xmin = iter%5 ? -14 : 0; c->xmax = 15;
            c->ymin = -13; c->ymax = iter%7 ? 15 : 0;
            s.c.first_slice_line = !!(iter & 4);
            s.c.mb_x = iter%6; s.c.mb_y = iter%5;
            av.mv0_threshold = iter%7 ? 0 : 65535;
            s.c.pict_type = iter&8 ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
            for (int i = 0; i < 64; i++) {
                c->map[i] = 0xc40239 + i*313;
                c->score_map[i] = 11*i;
            }
            for (int i = 0; i < 10; i++) {
                P[i][0] = iter%7 ? (c->xmin + (i*3+iter)%(1+c->xmax-c->xmin)) * (2 << c->flags) : 0;
                P[i][1] = iter%7 ? (c->ymin + (i+iter)%(1+c->ymax-c->ymin)) * (2 << c->flags) : 0;
            }
            int d = ff_epzs_motion_search(&s,&mx,&my,P,0,0,previous+24,
                                           iter&16 ? -16384 : 32768,0,16);
            int32_t result[] = { d,mx,my,c->skip,(int32_t)c->map_generation };
            if (fwrite(result,sizeof(result),1,stdout) != 1 ||
                fwrite(c->map,sizeof(c->map),1,stdout) != 1 ||
                fwrite(c->score_map,sizeof(c->score_map),1,stdout) != 1)
                return 1;
        }
    }
}
