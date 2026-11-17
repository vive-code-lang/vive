/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intreadwrite.h"
#ifdef VIVE_MPV_SUBPEL_LOCAL
#include VIVE_MPV_SUBPEL_LOCAL
#else
#include "vive_mpv_subpel.h"
#endif

typedef struct ViveSubpelJob {
    MPVEncContext *s;
    int size, height, src, ref, flags;
} ViveSubpelJob;

bool ff_vive_me_measure(uint64_t handle, uint64_t kind, uint64_t ax, uint64_t ay,
                        uint64_t dx, uint64_t dy, uint64_t *score)
{
    ViveSubpelJob *j = (ViveSubpelJob *)(uintptr_t)handle;
    MPVEncContext *s = j->s;
    MotionEstContext *c = &s->me;
    int x = (int32_t)ax, y = (int32_t)ay, size = j->size;
    if (kind == 1) {
        const uint8_t *ref = c->ref[j->ref][0] + x + (ptrdiff_t)y*c->stride;
        *score = c->pix_abs[size][dx+2*dy](NULL,c->src[j->src][0],ref,c->stride,j->height);
    } else {
        me_cmp_func *table = kind == 3 || kind == 5 ? c->me_cmp
                           : kind == 6 ? c->mb_cmp : c->me_sub_cmp;
        me_cmp_func luma = table[size], chroma = table[size+1];
        if (kind == 2)
            *score = cmp_hpel(s,x,y,dx,dy,size,j->height,j->ref,j->src,luma,chroma,j->flags);
        else if (kind == 3)
            *score = cmp_qpel(s,x,y,dx,dy,size,j->height,j->ref,j->src,luma,chroma,j->flags);
        else if (kind == 6)
            *score = cmp(s,x,y,dx,dy,size,j->height,j->ref,j->src,luma,chroma,j->flags);
        else
            *score = cmp(s,x,y,0,0,size,j->height,j->ref,j->src,luma,chroma,j->flags);
    }
    return true;
}

static int get_mb_score(MPVEncContext *s, int mx, int my, int src, int ref, int size, int h, int add)
{
    MotionEstContext *c = &s->me;
    ViveSubpelJob job = { s,size,h,src,ref,c->mb_flags };
    uint64_t result;
    av_assert0(vive_mpv_me_mb_score((uintptr_t)&job, c->current_mv_penalty-MAX_DMV, 2*MAX_DMV+1,
               mx,my,c->pred_x,c->pred_y,c->mb_penalty_factor,size,c->mb_flags & FLAG_QPEL,add,&result));
    return (int32_t)result;
}

int ff_get_mb_score(MPVEncContext *s, int mx, int my, int src, int ref, int size, int h, int add)
{
    return get_mb_score(s,mx,my,src,ref,size,h,add);
}

static int vive_subpel_search(MPVEncContext *s, int *mx, int *my, int dmin, int src, int ref,
                              int size, int h, int mode)
{
    MotionEstContext *c = &s->me;
    ViveSubpelJob job = { s,size,h,src,ref,c->sub_flags };
    uint8_t state[12], ranked[8*12];
    av_assert0(vive_mpv_me_refine((uintptr_t)&job,c->current_mv_penalty-MAX_DMV,2*MAX_DMV+1,
               (const uint8_t *)c->map,sizeof(c->map),(const uint8_t *)c->score_map,sizeof(c->score_map),
               state,sizeof(state),ranked,sizeof(ranked),mode,*mx,*my,dmin,c->skip,
               c->avctx->me_cmp != c->avctx->me_sub_cmp,size,c->xmin,c->xmax,c->ymin,c->ymax,
               c->pred_x,c->pred_y,c->sub_penalty_factor,c->penalty_factor,c->dia_size >= 2,
               c->avctx->me_subpel_quality,c->map_generation,HAVE_BIGENDIAN));
    *mx = (int32_t)AV_RL32(state);
    *my = (int32_t)AV_RL32(state+4);
    return (int32_t)(AV_RL32(state+8)^UINT32_C(0x80000000));
}

#define VIVE_SUBPEL_SEARCH(name, mode) \
static int name(MPVEncContext *s, int *mx, int *my, int dmin, int src, int ref, int size, int h) \
{ return vive_subpel_search(s,mx,my,dmin,src,ref,size,h,mode); }
VIVE_SUBPEL_SEARCH(no_sub_motion_search, 0)
VIVE_SUBPEL_SEARCH(sad_hpel_motion_search, 1)
VIVE_SUBPEL_SEARCH(hpel_motion_search, 2)
VIVE_SUBPEL_SEARCH(qpel_motion_search, 3)
#undef VIVE_SUBPEL_SEARCH
