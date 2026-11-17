/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_DIRECT_LOCAL
#include VIVE_AVC_DIRECT_LOCAL
#else
#include <vive_avc_direct.h>
#endif

typedef struct AvcDirect {
    const H264Context *h;
    H264SliceContext *sl;
} AvcDirect;

static AvcDirect *direct_call(uint64_t h) { return (AvcDirect *)(uintptr_t)h; }
static const H264Picture *col_picture(AvcDirect *j) { return j->sl->ref_list[1][0].parent; }

bool vv_avd_refs(uint64_t h, uint64_t list, uint64_t *count)
{
    *count = direct_call(h)->sl->ref_count[list];
    return true;
}
bool vv_avd_ref_poc(uint64_t h, uint64_t list, uint64_t i, uint64_t *poc)
{
    *poc = direct_call(h)->sl->ref_list[list][i].poc;
    return true;
}
bool vv_avd_ref_long(uint64_t h, uint64_t i, uint64_t *flag)
{
    *flag = direct_call(h)->sl->ref_list[0][i].parent->long_ref;
    return true;
}
bool vv_avd_current_poc(uint64_t h, uint64_t field, uint64_t *poc)
{
    const H264Picture *p = direct_call(h)->h->cur_pic_ptr;
    *poc = field == 2 ? p->poc : p->field_poc[field];
    return true;
}
bool vv_avd_col_poc(uint64_t h, uint64_t field, uint64_t *poc)
{
    *poc = col_picture(direct_call(h))->field_poc[field];
    return true;
}
static int *scale_row(H264SliceContext *sl, uint64_t field)
{
    return field == 2 ? sl->dist_scale_factor : sl->dist_scale_factor_field[field];
}
bool vv_avd_put_scale(uint64_t h, uint64_t field, uint64_t index, uint64_t value)
{
    scale_row(direct_call(h)->sl, field)[index] = value;
    return true;
}
bool vv_avd_report(uint64_t h, uint64_t event)
{
    AvcDirect *j = direct_call(h);
    switch (event) {
    case 0: avpriv_request_sample(j->h->avctx, "pocdiff overflow"); break;
    case 1: av_log(j->h->avctx, AV_LOG_DEBUG, "pocdiff0 overflow\n"); break;
    case 2: av_log(j->h->avctx, AV_LOG_ERROR, "co located POCs unavailable\n"); break;
    }
    return true;
}
bool vv_avd_ref_key(uint64_t h, uint64_t list, uint64_t i, uint64_t *frame, uint64_t *flag)
{
    H264Ref *r = &direct_call(h)->sl->ref_list[list][i];
    *frame = r->parent->frame_num;
    *flag = r->reference;
    return true;
}
bool vv_avd_ref_bits(uint64_t h, uint64_t list, uint64_t i, uint64_t *flag)
{
    *flag = direct_call(h)->sl->ref_list[list][i].reference;
    return true;
}
bool vv_avd_current_count(uint64_t h, uint64_t field, uint64_t list, uint64_t count)
{
    direct_call(h)->h->cur_pic_ptr->ref_count[field][list] = count;
    return true;
}
bool vv_avd_current_key(uint64_t h, uint64_t field, uint64_t list, uint64_t i, uint64_t key)
{
    direct_call(h)->h->cur_pic_ptr->ref_poc[field][list][i] = key;
    return true;
}
bool vv_avd_mirror_field(uint64_t h)
{
    H264Picture *p = direct_call(h)->h->cur_pic_ptr;
    memcpy(p->ref_count[1], p->ref_count[0], sizeof(p->ref_count[0]));
    memcpy(p->ref_poc[1], p->ref_poc[0], sizeof(p->ref_poc[0]));
    return true;
}
bool vv_avd_set_mbaff(uint64_t h, uint64_t value)
{
    direct_call(h)->h->cur_pic_ptr->mbaff = value;
    return true;
}
bool vv_avd_check_mbaff(uint64_t h, uint64_t value)
{
    av_assert0(direct_call(h)->h->cur_pic_ptr->mbaff == value);
    return true;
}
bool vv_avd_col_mbaff(uint64_t h, uint64_t *value)
{
    *value = col_picture(direct_call(h))->mbaff;
    return true;
}
bool vv_avd_col_count(uint64_t h, uint64_t field, uint64_t list, uint64_t *value)
{
    *value = col_picture(direct_call(h))->ref_count[field][list];
    return true;
}
bool vv_avd_col_key(uint64_t h, uint64_t field, uint64_t list, uint64_t i, uint64_t *value)
{
    *value = (uint32_t)col_picture(direct_call(h))->ref_poc[field][list][i];
    return true;
}
bool vv_avd_parity(uint64_t h, uint64_t value)
{
    direct_call(h)->sl->col_parity = value;
    return true;
}
bool vv_avd_fieldoff(uint64_t h, uint64_t value)
{
    direct_call(h)->sl->col_fieldoff = value;
    return true;
}
static int *motion_map(H264SliceContext *sl, uint64_t field, uint64_t list)
{
    return field == 2 ? sl->map_col_to_list0[list] : sl->map_col_to_list0_field[field][list];
}
bool vv_avd_zero_map(uint64_t h, uint64_t field, uint64_t list)
{
    H264SliceContext *sl = direct_call(h)->sl;
    memset(motion_map(sl, field, list), 0, sizeof(sl->map_col_to_list0[0]));
    return true;
}
bool vv_avd_map_at(uint64_t h, uint64_t field, uint64_t list, uint64_t i, uint64_t value)
{
    motion_map(direct_call(h)->sl, field, list)[i] = value;
    return true;
}

bool vv_avd_layout(uint64_t h, uint64_t *mx, uint64_t *my, uint64_t *xy,
                   uint64_t *stride, uint64_t *bstride, uint64_t *parity, uint64_t *offset, uint64_t *direct8)
{
    AvcDirect *j = direct_call(h);
    *mx = j->sl->mb_x;
    *my = j->sl->mb_y;
    *xy = j->sl->mb_xy;
    *stride = j->h->mb_stride;
    *bstride = j->h->b_stride;
    *parity = j->sl->col_parity;
    *offset = j->sl->col_fieldoff;
    *direct8 = j->h->ps.sps->direct_8x8_inference_flag;
    return true;
}
bool vv_avd_wait_info(uint64_t h, uint64_t *enabled, uint64_t *height, uint64_t *field, uint64_t *reference)
{
    AvcDirect *j = direct_call(h);
    *enabled = HAVE_THREADS && (j->h->avctx->active_thread_type & FF_THREAD_FRAME);
    *height = j->h->mb_height;
    *field = col_picture(j)->field_picture;
    *reference = j->sl->ref_list[1][0].reference;
    return true;
}
bool vv_avd_wait(uint64_t h, uint64_t row, uint64_t field)
{
#if HAVE_THREADS
    ff_thread_await_progress(&col_picture(direct_call(h))->tf, (int)row, field);
#endif
    return true;
}
bool vv_avd_macroblock(uint64_t h, uint64_t xy, uint64_t *kind)
{
    *kind = col_picture(direct_call(h))->mb_type[xy];
    return true;
}
bool vv_avd_col_ref(uint64_t h, uint64_t xy, uint64_t list, uint64_t index, uint64_t *value)
{
    *value = col_picture(direct_call(h))->ref_index[list][4 * xy + index];
    return true;
}
bool vv_avd_col_mv(uint64_t h, uint64_t xy, uint64_t list, uint64_t index, uint64_t *x, uint64_t *y)
{
    AvcDirect *j = direct_call(h);
    const int16_t *mv = col_picture(j)->motion_val[list][j->h->mb2b_xy[xy] + index];
    *x = mv[0]; *y = mv[1];
    return true;
}
bool vv_avd_col_info(uint64_t h, uint64_t *long_ref, uint64_t *mbaff, uint64_t *x264)
{
    AvcDirect *j = direct_call(h);
    *long_ref = col_picture(j)->long_ref;
    *mbaff = col_picture(j)->mbaff;
    *x264 = (uint32_t)j->h->x264_build;
    return true;
}
bool vv_avd_map_load(uint64_t h, uint64_t field, uint64_t list, uint64_t index, uint64_t *value)
{
    *value = motion_map(direct_call(h)->sl, field, list)[index];
    return true;
}
bool vv_avd_scale_load(uint64_t h, uint64_t field, uint64_t index, uint64_t *value)
{
    *value = scale_row(direct_call(h)->sl, field)[index];
    return true;
}

void ff_h264_direct_dist_scale_factor(const H264Context *h, H264SliceContext *sl)
{
    AvcDirect j = {h, sl};
    vive_avc_direct_distances((uintptr_t)&j, h->picture_structure, FRAME_MBAFF(h));
}

void ff_h264_direct_ref_list_init(const H264Context *h, H264SliceContext *sl)
{
    AvcDirect j = {h, sl};
    vive_avc_direct_lists((uintptr_t)&j, h->picture_structure, FRAME_MBAFF(h), h->setup_finished,
                          h->current_slice, sl->list_count, sl->slice_type_nos, sl->direct_spatial_mv_pred);
}

void ff_h264_pred_direct_motion(const H264Context *h, H264SliceContext *sl, int *mb_type)
{
    AvcDirect j = {h, sl};
    uint64_t result;
    assert(sl->ref_list[1][0].reference & 3);
    if (vive_avc_direct_motion((uintptr_t)&j, (uint8_t *)sl->ref_cache, sizeof(sl->ref_cache),
                               (uint8_t *)sl->mv_cache, sizeof(sl->mv_cache),
                               (uint8_t *)sl->sub_mb_type, sizeof(sl->sub_mb_type),
                               (uint32_t)*mb_type, sl->direct_spatial_mv_pred, sl->mb_y, FRAME_MBAFF(h),
                               HAVE_BIGENDIAN, &result))
        *mb_type = result;
}
