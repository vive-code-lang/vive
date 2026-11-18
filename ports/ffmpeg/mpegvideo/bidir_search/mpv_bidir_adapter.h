/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPV_BIDIR_LOCAL
#include VIVE_MPV_BIDIR_LOCAL
#else
#include "vive_mpv_bidir.h"
#endif

bool ff_vive_me_bidir_predict(uint64_t job,uint64_t quarter,uint64_t avg,uint64_t table,
                              uint64_t phase,uint64_t x,uint64_t y,uint64_t height)
{
    MPVEncContext *s = (MPVEncContext *)(uintptr_t)job;
    MotionEstContext *c = &s->me;
    ptrdiff_t stride = c->stride;
    const uint8_t *src = c->ref[avg ? 2 : 0][0] + (int32_t)x + (int32_t)y*stride;
    if (quarter)
        (avg ? s->c.qdsp.avg_qpel_pixels_tab : s->c.qdsp.put_qpel_pixels_tab)[table][phase](c->scratchpad,src,stride);
    else
        (avg ? s->c.hdsp.avg_pixels_tab : s->c.hdsp.put_pixels_tab)[table][phase](c->scratchpad,src,stride,height);
    return true;
}

bool ff_vive_me_bidir_distortion(uint64_t job,uint64_t size,uint64_t height,uint64_t *score)
{
    MPVEncContext *s = (MPVEncContext *)(uintptr_t)job;
    MotionEstContext *c = &s->me;
    *score = c->mb_cmp[size](s,c->src[0][0],c->scratchpad,c->stride,height);
    return true;
}

static int bidir_refine(MPVEncContext *s,int mb_x,int mb_y)
{
    MotionEstContext *c = &s->me;
    const int i = mb_y*s->c.mb_stride + mb_x;
    int16_t (*forward)[2] = s->b_bidir_forw_mv_table, (*backward)[2] = s->b_bidir_back_mv_table;
    uint8_t seen[256];
    uint64_t count,fx,fy,bx,by,cost;
    forward[i][0] = s->b_forw_mv_table[i][0]; forward[i][1] = s->b_forw_mv_table[i][1];
    backward[i][0] = s->b_back_mv_table[i][0]; backward[i][1] = s->b_back_mv_table[i][1];
    av_assert0(vive_mpv_me_bidir_candidates(c->avctx->bidir_refine,&count));
    av_assert0(vive_mpv_me_bidir((uintptr_t)s,c->mv_penalty[s->f_code],2*MAX_DMV+1,
               c->mv_penalty[s->b_code],2*MAX_DMV+1,seen,sizeof(seen),count,s->c.quarter_sample,
               1+(c->sub_flags & FLAG_QPEL),c->mb_penalty_factor,c->xmin,c->xmax,c->ymin,c->ymax,
               forward[i][0],forward[i][1],backward[i][0],backward[i][1],forward[i-1][0],forward[i-1][1],
               backward[i-1][0],backward[i-1][1],&fx,&fy,&bx,&by,&cost));
    forward[i][0] = fx; forward[i][1] = fy;
    backward[i][0] = bx; backward[i][1] = by;
    return (int32_t)cost;
}
