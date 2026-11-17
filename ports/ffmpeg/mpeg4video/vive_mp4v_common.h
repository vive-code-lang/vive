/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mp4v.h>
int ff_mpeg4_get_video_packet_prefix_length(enum AVPictureType type, int f_code, int b_code)
{
    uint64_t length;
    return vive_mp4v_prefix(type, f_code, b_code, &length) ? (int)length : -1;
}
void ff_mpeg4_clean_buffers(MpegEncContext *s)
{
    uint64_t y, u, v, ny, nc;
    if (!vive_mp4v_clean_ranges(s->mb_x, s->mb_y, s->mb_height, s->b8_stride, s->mb_stride,
                                &y, &u, &v, &ny, &nc)) return;
    memset(s->ac_val+(ptrdiff_t)(int64_t)y,0,ny*sizeof(*s->ac_val));
    memset(s->ac_val+(ptrdiff_t)(int64_t)u,0,nc*sizeof(*s->ac_val));
    memset(s->ac_val+(ptrdiff_t)(int64_t)v,0,nc*sizeof(*s->ac_val));
    for (int list=0;list<2;list++) memset(s->last_mv[list][0],0,sizeof(s->last_mv[list][0]));
}
void ff_mpeg4_init_direct_mv(MpegEncContext *s)
{
    vive_mp4v_scale_table((uint8_t *)s->direct_scale_mv,sizeof(s->direct_scale_mv),
                          FF_ARRAY_ELEMS(s->direct_scale_mv[0]),HAVE_BIGENDIAN,s->pb_time,s->pp_time);
}
#define MOTION_JOB MpegEncContext *s = (MpegEncContext *)(uintptr_t)job
static inline bool ff_vive_mp4v_descriptor(uint64_t job, uint64_t *shape, uint64_t *workaround,
                                           uint64_t *quarter, uint64_t *top, uint64_t *pb, uint64_t *pp,
                                           uint64_t *field_pb, uint64_t *field_pp)
{
    MOTION_JOB;
    *shape = s->next_pic.mb_type[s->mb_x + s->mb_y * s->mb_stride];
    *workaround = !!(s->avctx->workaround_bugs & FF_BUG_DIRECT_BLOCKSIZE);
    *quarter = s->quarter_sample; *top = s->top_field_first;
    *pb = s->pb_time; *pp = s->pp_time;
    *field_pb = s->pb_field_time; *field_pp = s->pp_field_time;
    return true;
}
static inline bool ff_vive_mp4v_set_motion_kind(uint64_t job, uint64_t kind)
{
    MOTION_JOB;
    s->mv_type = kind;
    return true;
}
static inline bool ff_vive_mp4v_frame_vector(uint64_t job, uint64_t lane, uint64_t *x, uint64_t *y)
{
    MOTION_JOB;
    const int16_t *v = s->next_pic.motion_val[0][s->block_index[lane]];
    *x = v[0]; *y = v[1];
    return true;
}
static inline bool ff_vive_mp4v_field_vector(uint64_t job, uint64_t lane, uint64_t *field, uint64_t *x, uint64_t *y)
{
    MOTION_JOB;
    const int index = s->mb_x + s->mb_y * s->mb_stride;
    const int16_t *v = s->p_field_mv_table[lane][0][index];
    *field = s->next_pic.ref_index[0][4 * index + 2 * lane];
    *x = v[0]; *y = v[1];
    return true;
}
static inline bool ff_vive_mp4v_set_reference(uint64_t job, uint64_t lane, uint64_t field)
{
    MOTION_JOB;
    s->field_select[0][lane] = field; s->field_select[1][lane] = lane;
    return true;
}
static inline bool ff_vive_mp4v_set_vector(uint64_t job, uint64_t lane,
                                           uint64_t x1, uint64_t y1, uint64_t x2, uint64_t y2)
{
    MOTION_JOB;
    s->mv[0][lane][0] = x1; s->mv[0][lane][1] = y1;
    s->mv[1][lane][0] = x2; s->mv[1][lane][1] = y2;
    return true;
}
#undef MOTION_JOB
#include <vive_mp4v_motion_local.h>
int ff_mpeg4_set_direct_mv(MpegEncContext *s, int mx, int my)
{
    uint64_t flags;
    return vive_mp4v_direct((uintptr_t)s, (const uint8_t *)s->direct_scale_mv, sizeof(s->direct_scale_mv),
                            FF_ARRAY_ELEMS(s->direct_scale_mv[0]), HAVE_BIGENDIAN, (int64_t)mx, (int64_t)my,
                            &flags) ? (int)flags : 0;
}
