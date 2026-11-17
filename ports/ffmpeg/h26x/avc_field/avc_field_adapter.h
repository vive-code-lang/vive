/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_FIELD_LOCAL
#include VIVE_AVC_FIELD_LOCAL
#else
#include <vive_avc_field.h>
#endif

typedef struct AvcField {
    H264Context *h;
    const H264SliceContext *sl;
    const H2645NAL *nal;
} AvcField;

static AvcField *avc_field(uint64_t job) { return (AvcField *)(uintptr_t)job; }
static H264Picture *avc_field_picture(uint64_t address) { return (H264Picture *)(uintptr_t)address; }

bool vvaf_parameters(uint64_t job, uint64_t first, uint64_t *rc)
{
    AvcField *j = avc_field(job);
    *rc = h264_init_ps(j->h, j->sl, first);
    return true;
}
bool vvaf_inputs(uint64_t job, uint64_t *restricted, uint64_t *reorder, uint64_t *signalled,
                 uint64_t *old_drop, uint64_t *old_structure, uint64_t *ref, uint64_t *structure,
                 uint64_t *idr, uint64_t *intra, uint64_t *idr_id)
{
    AvcField *j = avc_field(job);
    H264Context *h = j->h;
    *restricted = h->ps.sps->bitstream_restriction_flag;
    *reorder = h->avctx->has_b_frames;
    *signalled = h->ps.sps->num_reorder_frames;
    *old_drop = h->droppable;
    *old_structure = h->picture_structure;
    *ref = j->nal->ref_idc;
    *structure = j->sl->picture_structure;
    *idr = j->nal->type == H264_NAL_IDR_SLICE;
    *intra = h->picture_intra_only;
    *idr_id = j->sl->idr_pic_id;
    return true;
}
bool vvaf_reorder(uint64_t job, uint64_t count) { avc_field(job)->h->avctx->has_b_frames = count; return true; }
bool vvaf_mode(uint64_t job, uint64_t structure, uint64_t drop)
{
    H264Context *h = avc_field(job)->h;
    h->picture_structure = structure;
    h->droppable = drop;
    return true;
}
bool vvaf_is_field(uint64_t job, uint64_t *field) { *field = !!FIELD_PICTURE(avc_field(job)->h); return true; }
bool vvaf_slice_poc(uint64_t job)
{
    AvcField *j = avc_field(job);
    H264POCContext *p = &j->h->poc;
    p->frame_num = j->sl->frame_num;
    p->poc_lsb = j->sl->poc_lsb;
    p->delta_poc_bottom = j->sl->delta_poc_bottom;
    p->delta_poc[0] = j->sl->delta_poc[0];
    p->delta_poc[1] = j->sl->delta_poc[1];
    return true;
}
bool vvaf_offset(uint64_t job, uint64_t offset) { avc_field(job)->h->poc_offset = offset; return true; }
bool vvaf_frames(uint64_t job, uint64_t *frame, uint64_t *previous, uint64_t *log, uint64_t *count,
                 uint64_t *first, uint64_t *allow, uint64_t *explode)
{
    H264Context *h = avc_field(job)->h;
    *frame = h->poc.frame_num;
    *previous = h->poc.prev_frame_num;
    *log = h->ps.sps->log2_max_frame_num;
    *count = h->ps.sps->ref_frame_count;
    *first = h->first_field;
    *allow = h->ps.sps->gaps_in_frame_num_allowed_flag;
    *explode = !!(h->avctx->err_recognition & AV_EF_EXPLODE);
    return true;
}
bool vvaf_previous(uint64_t job, uint64_t prev) { avc_field(job)->h->poc.prev_frame_num = prev; return true; }
bool vvaf_current_field(uint64_t job, uint64_t half, uint64_t *picture, uint64_t *number,
                        uint64_t *delayed, uint64_t *owned)
{
    H264Context *h = avc_field(job)->h;
    H264Picture *p = h->cur_pic_ptr;
    av_assert0(p && p->f->buf[0]);
    assert(p->reference != DELAYED_PIC_REF);
    *picture = (uintptr_t)p;
    *number = p->frame_num;
    *delayed = !!(p->reference & DELAYED_PIC_REF);
    *owned = p->tf.owner[half] == h->avctx;
    return true;
}
bool vvaf_progress(uint64_t picture, uint64_t field)
{
    ff_thread_report_progress(&avc_field_picture(picture)->tf, INT_MAX, field);
    return true;
}
bool vvaf_mode_error(uint64_t job, uint64_t reason, uint64_t old, uint64_t current, uint64_t *code)
{
    AVCodecContext *c = avc_field(job)->h->avctx;
    if (reason) {
        avpriv_request_sample(c, "Found reference and non-reference fields in the same frame, which");
        *code = AVERROR_PATCHWELCOME;
    } else {
        av_log(c, AV_LOG_ERROR, "Invalid field mode combination %d/%d\n", (int)old, (int)current);
        *code = AVERROR_INVALIDDATA;
    }
    return true;
}
bool vvaf_first(uint64_t job, uint64_t first) { avc_field(job)->h->first_field = first; return true; }
bool vvaf_short(uint64_t job, uint64_t *picture)
{
    H264Context *h = avc_field(job)->h;
    *picture = (uintptr_t)(h->short_ref_count ? h->short_ref[0] : NULL);
    return true;
}
bool vvaf_gap_notice(uint64_t job, uint64_t frame, uint64_t prev)
{
    av_log(avc_field(job)->h->avctx, AV_LOG_DEBUG, "Frame num gap %d %d\n", (int)frame, (int)prev);
    return true;
}
bool vvaf_history_count(uint64_t job, uint64_t *size)
{
    *size = FF_ARRAY_ELEMS(avc_field(job)->h->last_pocs);
    return true;
}
bool vvaf_history_at(uint64_t job, uint64_t i, uint64_t value)
{
    avc_field(job)->h->last_pocs[i] = value;
    return true;
}
bool vvaf_new_picture(uint64_t job, uint64_t *status)
{
    *status = h264_frame_start(avc_field(job)->h);
    return true;
}
bool vvaf_gap_picture(uint64_t job, uint64_t number, uint64_t invalid, uint64_t *picture)
{
    H264Picture *p = avc_field(job)->h->cur_pic_ptr;
    p->frame_num = number;
    p->invalid_gap = invalid;
    *picture = (uintptr_t)p;
    return true;
}
bool vvaf_marking(uint64_t job, uint64_t *status)
{
    H264Context *h = avc_field(job)->h;
    h->explicit_ref_marking = 0;
    *status = ff_h264_execute_ref_pic_marking(h);
    return true;
}
bool vvaf_shape(uint64_t picture, uint64_t *w, uint64_t *h, uint64_t *format,
                uint64_t *field, uint64_t *poc, uint64_t *gray)
{
    H264Picture *p = avc_field_picture(picture);
    *w = p->f->width;
    *h = p->f->height;
    *format = p->f->format;
    *field = p->field_picture;
    *poc = p->poc;
    *gray = p->gray;
    return true;
}
bool vvaf_await(uint64_t picture, uint64_t field)
{
    ff_thread_await_progress(&avc_field_picture(picture)->tf, INT_MAX, field);
    return true;
}
bool vvaf_share_picture(uint64_t dest, uint64_t src, uint64_t *status)
{
    H264Picture *p = avc_field_picture(dest);
    ff_thread_release_ext_buffer(&p->tf);
    p->tf.f = p->f;
    *status = ff_thread_ref_frame(&p->tf, &avc_field_picture(src)->tf);
    return true;
}
bool vvaf_poc_gray(uint64_t picture, uint64_t poc, uint64_t gray)
{
    H264Picture *p = avc_field_picture(picture);
    p->poc = poc;
    p->gray = gray;
    return true;
}
bool vvaf_conceal_state(uint64_t job, uint64_t *recovered, uint64_t *hardware,
                        uint64_t *luma, uint64_t *chroma)
{
    H264Context *h = avc_field(job)->h;
    *recovered = h->frame_recovered;
    *hardware = h->avctx->hwaccel != NULL;
    *luma = h->ps.sps->bit_depth_luma;
    *chroma = h->ps.sps->bit_depth_chroma;
    return true;
}
bool vvaf_color(uint64_t picture, uint64_t y, uint64_t uv)
{
    const int c[4] = { (int)y, (int)uv, (int)uv, -1 };
    color_frame(avc_field_picture(picture)->f, c);
    return true;
}
bool vvaf_gray(uint64_t picture) { avc_field_picture(picture)->gray = 1; return true; }
bool vvaf_number(uint64_t picture, uint64_t n) { avc_field_picture(picture)->frame_num = n; return true; }
bool vvaf_pair_status(uint64_t job, uint64_t *first, uint64_t *missing, uint64_t *current)
{
    H264Context *h = avc_field(job)->h;
    *first = h->first_field;
    *missing = h->missing_fields;
    *current = (uintptr_t)h->cur_pic_ptr;
    return true;
}
bool vvaf_missing(uint64_t job, uint64_t count) { avc_field(job)->h->missing_fields = count; return true; }
bool vvaf_drop_current(uint64_t job) { avc_field(job)->h->cur_pic_ptr = NULL; return true; }
bool vvaf_continue(uint64_t job, uint64_t field)
{
    H264Context *h = avc_field(job)->h;
    release_unused_pictures(h, 0);
    h->cur_pic_ptr->tf.owner[field] = h->avctx;
    return true;
}
bool vvaf_map_inputs(uint64_t job, uint64_t *height, uint64_t *stride)
{
    H264Context *h = avc_field(job)->h;
    *height = h->mb_height;
    *stride = h->mb_stride;
    return true;
}
bool vvaf_clear_map(uint64_t job, uint64_t start, uint64_t count)
{
    H264Context *h = avc_field(job)->h;
    return vive_avc_field_fill((uint8_t *)(h->slice_table + start), count * sizeof(*h->slice_table));
}
bool vvaf_finish_poc(uint64_t job, uint64_t *status)
{
    AvcField *j = avc_field(job);
    H264Context *h = j->h;
    *status = ff_h264_init_poc(h->cur_pic_ptr->field_poc, &h->cur_pic_ptr->poc, h->ps.sps, &h->poc,
                               h->picture_structure, j->nal->ref_idc);
    return true;
}
bool vvaf_commit_marking(uint64_t job, uint64_t idr)
{
    AvcField *j = avc_field(job);
    size_t bytes = j->sl->nb_mmco * sizeof(*j->sl->mmco);
    av_assert0(vive_avc_field_copy((const uint8_t *)j->sl->mmco, bytes, (uint8_t *)j->h->mmco, bytes));
    j->h->nb_mmco = j->sl->nb_mmco;
    j->h->explicit_ref_marking = j->sl->explicit_ref_marking;
    j->h->picture_idr = idr;
    return true;
}
bool vvaf_recovery_in(uint64_t job, uint64_t *frame, uint64_t *log, uint64_t *valid, uint64_t *count,
                      uint64_t *intra, uint64_t *next, uint64_t *picture, uint64_t *stream)
{
    AvcField *j = avc_field(job);
    H264Context *h = j->h;
    *frame = h->poc.frame_num;
    *log = h->ps.sps->log2_max_frame_num;
    *valid = h->valid_recovery_point;
    *count = h->sei.recovery_point.recovery_frame_cnt;
    *intra = j->sl->slice_type_nos == AV_PICTURE_TYPE_I;
    *next = h->recovery_frame;
    *picture = h->cur_pic_ptr->recovered;
    *stream = h->frame_recovered;
    return true;
}
bool vvaf_recovery(uint64_t job, uint64_t valid, uint64_t next, uint64_t picture, uint64_t stream, uint64_t idr)
{
    H264Context *h = avc_field(job)->h;
    h->valid_recovery_point = valid;
    h->recovery_frame = next;
    h->cur_pic_ptr->recovered = picture;
    h->frame_recovered = stream;
    h->cur_pic_ptr->f->flags |= AV_FRAME_FLAG_KEY * idr;
    return true;
}
bool vvaf_export(uint64_t job, uint64_t *rc) { *rc = h264_export_frame_props(avc_field(job)->h); return true; }
bool vvaf_select(uint64_t job, uint64_t *rc) { *rc = h264_select_output_frame(avc_field(job)->h); return true; }

static int avc_field_decode(H264Context *h, const H264SliceContext *sl, const H2645NAL *nal, int first)
{
    AvcField j = { h, sl, nal };
    uint64_t rc;
    av_assert0(vive_avc_field_start((uintptr_t)&j, first, &rc));
    return (int)rc;
}
