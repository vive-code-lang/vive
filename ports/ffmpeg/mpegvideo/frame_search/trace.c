/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define ff_pre_estimate_p_frame_motion pre_original
#define ff_estimate_p_frame_motion p_original
#define ff_estimate_b_frame_motion b_original
#include "motion_est.c"
#undef ff_pre_estimate_p_frame_motion
#undef ff_estimate_p_frame_motion
#undef ff_estimate_b_frame_motion

int ff_pre_estimate_p_frame_motion(MPVEncContext *s, int x, int y);
void ff_estimate_p_frame_motion(MPVEncContext *s, int x, int y);
void ff_estimate_b_frame_motion(MPVEncContext *s, int x, int y);

static FILE *trace;

static void record(MPVEncContext *s, int kind, int x, int y, int rc)
{
    int xy=y*s->c.mb_stride+x;
    MotionEstContext *c=&s->me;
    if (!trace) {
        trace=fopen(getenv("VIVE_PICTURE_TRACE"),"wb");
        if (!trace) abort();
    }
    fprintf(trace,"%d %d %d %d %d %d %d",kind,x,y,rc,c->pred_x,c->pred_y,c->skip);
    if (kind!=0)
        fprintf(trace," %d %d %lld %lld",s->mb_type[xy],s->mc_mb_var[xy],
                (long long)c->mc_mb_var_sum_temp,(long long)c->scene_change_score);
    if (kind==1) {
        fprintf(trace," %d %d %lld",s->mb_mean[xy],s->mb_var[xy],(long long)c->mb_var_sum_temp);
        for (int i=0;i<4;i++) {
            int16_t *v=s->c.cur_pic.motion_val[0][s->c.block_index[i]];
            fprintf(trace," %d %d",v[0],v[1]);
        }
    }
    if (kind==2) {
        int16_t (*tables[])[2]={s->b_forw_mv_table,s->b_back_mv_table,s->b_bidir_forw_mv_table,
                                 s->b_bidir_back_mv_table,s->b_direct_mv_table};
        for (int i=0;i<5;i++)
            fprintf(trace," %d %d",tables[i][xy][0],tables[i][xy][1]);
    } else {
        fprintf(trace," %d %d",s->p_mv_table[xy][0],s->p_mv_table[xy][1]);
    }
    fputc('\n',trace);
}

int ff_pre_estimate_p_frame_motion(MPVEncContext *s, int x, int y)
{
    int rc=pre_original(s,x,y);
    record(s,0,x,y,rc);
    return rc;
}
void ff_estimate_p_frame_motion(MPVEncContext *s, int x, int y)
{
    p_original(s,x,y);
    record(s,1,x,y,0);
}
void ff_estimate_b_frame_motion(MPVEncContext *s, int x, int y)
{
    b_original(s,x,y);
    record(s,2,x,y,0);
}
