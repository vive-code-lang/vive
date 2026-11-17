/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPV_ME_PARTS_LOCAL
#include VIVE_MPV_ME_PARTS_LOCAL
#else
#include "vive_mpv_me_parts.h"
#endif

typedef int16_t (*ViveVectorTable)[2];
typedef struct ViveMEPart {
    MPVEncContext *s;
    ViveVectorTable (*tables)[2];
    uint8_t **field_select;
    int predictors[10][2];
} ViveMEPart;

static int16_t (*me_part_vectors(ViveMEPart *j,unsigned b,unsigned f))[2]
{
    MPVEncContext *s = j->s;
    if (j->tables)
        return j->tables[b][f] + s->c.mb_x + s->c.mb_y*s->c.mb_stride;
    return s->c.cur_pic.motion_val[0] + s->c.block_index[b];
}

bool ff_vive_me_part_attach(uint64_t handle,uint64_t source,uint64_t dest,
                            uint64_t base,uint64_t plane,uint64_t offset)
{
    MotionEstContext *c = &((ViveMEPart *)(uintptr_t)handle)->s->me;
    const uint8_t *(*planes)[4] = source ? c->src : c->ref;
    planes[dest][plane] = planes[base][plane] + offset;
    return true;
}

bool ff_vive_me_part_read(uint64_t handle,uint64_t block,uint64_t field,uint64_t delta,
                          uint64_t *x,uint64_t *y)
{
    int16_t (*mv)[2] = me_part_vectors((ViveMEPart *)(uintptr_t)handle,block,field);
    *x = mv[(ptrdiff_t)delta][0]; *y = mv[(ptrdiff_t)delta][1];
    return true;
}

bool ff_vive_me_part_save(uint64_t handle,uint64_t block,uint64_t field,uint64_t x,uint64_t y)
{
    int16_t (*mv)[2] = me_part_vectors((ViveMEPart *)(uintptr_t)handle,block,field);
    (*mv)[0] = x; (*mv)[1] = y;
    return true;
}

bool ff_vive_me_part_bounds(uint64_t handle,uint64_t xmin,uint64_t xmax,uint64_t ymin,uint64_t ymax,
                            uint64_t stride,uint64_t uvstride)
{
    MotionEstContext *c = &((ViveMEPart *)(uintptr_t)handle)->s->me;
    c->xmin = xmin; c->xmax = xmax; c->ymin = ymin; c->ymax = ymax;
    c->stride = stride; c->uvstride = uvstride;
    return true;
}

bool ff_vive_me_part_predictor(uint64_t handle,uint64_t x,uint64_t y)
{
    MotionEstContext *c = &((ViveMEPart *)(uintptr_t)handle)->s->me;
    c->pred_x = x; c->pred_y = y;
    return true;
}

bool ff_vive_me_part_full(uint64_t handle,uint64_t block,uint64_t field,uint64_t src,uint64_t ref,
                          uint64_t scale,uint64_t size,uint64_t *x,uint64_t *y,uint64_t *d)
{
    ViveMEPart *j = (ViveMEPart *)(uintptr_t)handle;
    const int16_t (*history)[2] = j->tables ? j->tables[block][field] : j->s->p_mv_table;
    int mx,my;
    *d = epzs_motion_search2(j->s,&mx,&my,j->predictors,src,ref,history,scale,size);
    *x = mx; *y = my;
    return true;
}

bool ff_vive_me_part_refine(uint64_t handle,uint64_t x,uint64_t y,uint64_t d,uint64_t src,uint64_t ref,
                            uint64_t size,uint64_t *mx,uint64_t *my,uint64_t *cost)
{
    MPVEncContext *s = ((ViveMEPart *)(uintptr_t)handle)->s;
    int vx = x,vy = y;
    *cost = s->me.sub_motion_search(s,&vx,&vy,d,src,ref,size,8);
    *mx = vx; *my = vy;
    return true;
}

bool ff_vive_me_part_transfer(uint64_t handle,uint64_t quarter,uint64_t size,uint64_t phase,uint64_t plane,
                              uint64_t ref,uint64_t x,uint64_t y,uint64_t dx,uint64_t dy,uint64_t stride,uint64_t height)
{
    MPVEncContext *s = ((ViveMEPart *)(uintptr_t)handle)->s;
    MotionEstContext *c = &s->me;
    const uint8_t *src = plane ? s->c.last_pic.data[plane] : c->ref[ref][0];
    src += (int32_t)x + (int32_t)y*(ptrdiff_t)stride;
    uint8_t *dst = c->scratchpad + dx + dy*stride;
    if (quarter) c->qpel_put[size][phase](dst,src,stride);
    else c->hpel_put[size][phase](dst,src,stride,height);
    return true;
}

bool ff_vive_me_part_pixels(uint64_t handle,uint64_t plane,uint64_t block,uint64_t from_block,
                            uint64_t x,uint64_t y,uint64_t dx,uint64_t dy,uint64_t stride,
                            uint64_t size,uint64_t height,uint64_t *cost)
{
    MPVEncContext *s = ((ViveMEPart *)(uintptr_t)handle)->s;
    MotionEstContext *c = &s->me;
    const uint8_t *src = from_block ? c->src[block][plane] : s->new_pic->data[plane];
    *cost = c->mb_cmp[size](s,src + x + y*stride,c->scratchpad + dx + dy*stride,stride,height);
    return true;
}

bool ff_vive_me_part_field(uint64_t handle,uint64_t block,uint64_t *field)
{
    ViveMEPart *j = (ViveMEPart *)(uintptr_t)handle;
    *field = j->field_select[block][j->s->c.mb_x+j->s->c.mb_y*j->s->c.mb_stride];
    return true;
}

bool ff_vive_me_part_select(uint64_t handle,uint64_t block,uint64_t field)
{
    ViveMEPart *j = (ViveMEPart *)(uintptr_t)handle;
    j->field_select[block][j->s->c.mb_x+j->s->c.mb_y*j->s->c.mb_stride] = field;
    return true;
}

static int me_part_finish(MotionEstContext *c,uint64_t total,uint64_t same)
{
    uint64_t cost;
    av_assert0(vive_mpv_me_part_finish(total,same,(c->avctx->mb_cmp & 255) == FF_CMP_RD,c->mb_penalty_factor,&cost));
    return (int32_t)cost;
}

static int h263_mv4_search(MPVEncContext *s,int mx,int my,int shift)
{
    MotionEstContext *c = &s->me;
    ViveMEPart j = { .s = s };
    uint64_t total,same;
    av_assert0(vive_mpv_me_four((uintptr_t)&j,(uint8_t *)j.predictors,sizeof(j.predictors),
            c->current_mv_penalty-MAX_DMV,2*MAX_DMV+1,mx,my,shift,s->c.width,s->c.height,s->c.mb_x,
            s->c.mb_y,c->stride,s->c.uvlinesize,s->c.b8_stride,c->xmin,c->xmax,c->ymin,c->ymax,
            s->c.first_slice_line,c->unrestricted_mv,s->c.quarter_sample,c->me_sub_cmp[0] != c->mb_cmp[0],
            c->avctx->mb_cmp & FF_CMP_CHROMA,c->mb_penalty_factor,HAVE_BIGENDIAN,&total,&same));
    return me_part_finish(c,total,same);
}

static int interlaced_search(MPVEncContext *s,int ref,ViveVectorTable tables[2][2],
                             uint8_t *select[2],int mx,int my,int user)
{
    MotionEstContext *c = &s->me;
    ViveMEPart j = { .s = s,.tables = tables,.field_select = select };
    uint64_t total,same;
    av_assert0(vive_mpv_me_fields((uintptr_t)&j,(uint8_t *)j.predictors,sizeof(j.predictors),
            c->current_mv_penalty-MAX_DMV,2*MAX_DMV+1,ref,mx,my,user,s->c.first_slice_line,
            c->xmin,c->xmax,c->ymin,c->ymax,s->c.linesize,s->c.uvlinesize,c->stride,c->uvstride,
            s->c.mb_stride,c->flags & FLAG_CHROMA,c->me_sub_cmp[0] != c->mb_cmp[0],
            c->mb_penalty_factor,HAVE_BIGENDIAN,&total,&same));
    return me_part_finish(c,total,same);
}
