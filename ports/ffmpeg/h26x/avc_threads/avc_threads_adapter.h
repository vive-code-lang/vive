/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_THREADS_LOCAL
#include VIVE_AVC_THREADS_LOCAL
#else
#include <vive_avc_threads.h>
#endif
static int h264_slice_header_init(H264Context *h);

typedef struct AvcThreadPair {
    H264Context *dst;
    const H264Context *src;
} AvcThreadPair;

static AvcThreadPair *avc_thread(uint64_t job) { return (AvcThreadPair *)(uintptr_t)job; }

bool vvath_shape(uint64_t job, uint64_t source, uint64_t *init, uint64_t *has, uint64_t *w, uint64_t *h,
                 uint64_t *mbw, uint64_t *mbh, uint64_t *depth, uint64_t *chroma, uint64_t *matrix)
{
    const AvcThreadPair *j = avc_thread(job);
    const H264Context *c = source ? j->src : j->dst;
    const SPS *s = c->ps.sps;
    *init = c->context_initialized;
    *has = s != NULL;
    *w = c->width;
    *h = c->height;
    *mbw = c->mb_width;
    *mbh = c->mb_height;
    *depth = s ? s->bit_depth_luma : 0;
    *chroma = s ? s->chroma_format_idc : 0;
    *matrix = s ? s->vui.matrix_coeffs : 0;
    return true;
}
bool vvath_blocks(uint64_t job)
{
    AvcThreadPair *j = avc_thread(job);
    return vive_avc_thread_bytes((const uint8_t *)j->src->block_offset, sizeof(j->src->block_offset),
                                 (uint8_t *)j->dst->block_offset, sizeof(j->dst->block_offset));
}
bool vvath_layout(uint64_t job, uint64_t *sps, uint64_t *pps, uint64_t *pictures, uint64_t *base,
                  uint64_t *dest, uint64_t *bytes, uint64_t *short_size, uint64_t *long_size, uint64_t *delayed)
{
    AvcThreadPair *j = avc_thread(job);
    *sps = FF_ARRAY_ELEMS(j->src->ps.sps_list);
    *pps = FF_ARRAY_ELEMS(j->src->ps.pps_list);
    *pictures = FF_ARRAY_ELEMS(j->src->DPB);
    *base = (uintptr_t)j->src->DPB;
    *dest = (uintptr_t)j->dst->DPB;
    *bytes = sizeof(*j->src->DPB);
    *short_size = FF_ARRAY_ELEMS(j->src->short_ref);
    *long_size = FF_ARRAY_ELEMS(j->src->long_ref);
    *delayed = FF_ARRAY_ELEMS(j->src->delayed_pic);
    return true;
}
bool vvath_parameter(uint64_t job, uint64_t role, uint64_t i)
{
    AvcThreadPair *j = avc_thread(job);
    if (role)
        av_refstruct_replace(&j->dst->ps.pps_list[i], j->src->ps.pps_list[i]);
    else
        av_refstruct_replace(&j->dst->ps.sps_list[i], j->src->ps.sps_list[i]);
    return true;
}
bool vvath_active(uint64_t job)
{
    AvcThreadPair *j = avc_thread(job);
    av_refstruct_replace(&j->dst->ps.pps, j->src->ps.pps);
    j->dst->ps.sps = j->src->ps.sps;
    return true;
}
bool vvath_geometry(uint64_t job)
{
    AvcThreadPair *j = avc_thread(job);
    H264Context *h = j->dst;
    const H264Context *s = j->src;
    h->width = s->width;
    h->height = s->height;
    h->mb_height = s->mb_height;
    h->mb_width = s->mb_width;
    h->mb_num = s->mb_num;
    h->mb_stride = s->mb_stride;
    h->b_stride = s->b_stride;
    h->x264_build = s->x264_build;
    return true;
}
bool vvath_header(uint64_t job, uint64_t *status)
{
    *status = h264_slice_header_init(avc_thread(job)->dst);
    return true;
}
bool vvath_header_error(uint64_t job)
{
    av_log(avc_thread(job)->dst->avctx, AV_LOG_ERROR, "h264_slice_header_init() failed");
    return true;
}
bool vvath_structure(uint64_t job)
{
    AvcThreadPair *j = avc_thread(job);
    H264Context *h = j->dst;
    const H264Context *s = j->src;
    h->width_from_caller = s->width_from_caller;
    h->height_from_caller = s->height_from_caller;
    h->first_field = s->first_field;
    h->picture_structure = s->picture_structure;
    h->mb_aff_frame = s->mb_aff_frame;
    h->droppable = s->droppable;
    return true;
}
bool vvath_replace(uint64_t job, uint64_t i, uint64_t *status)
{
    AvcThreadPair *j = avc_thread(job);
    if (i == FF_ARRAY_ELEMS(j->src->DPB))
        *status = ff_h264_replace_picture(&j->dst->cur_pic, &j->src->cur_pic);
    else
        *status = ff_h264_replace_picture(&j->dst->DPB[i], &j->src->DPB[i]);
    return true;
}
bool vvath_read(uint64_t job, uint64_t role, uint64_t i, uint64_t *pointer)
{
    const H264Context *h = avc_thread(job)->src;
    H264Picture *const *table[] = {&h->cur_pic_ptr, h->short_ref, h->long_ref, h->delayed_pic};
    *pointer = (uintptr_t)table[role][i];
    if (role)
        av_assert1(!*pointer || (*pointer >= (uintptr_t)h && *pointer < (uintptr_t)(h+1)));
    return true;
}
bool vvath_write(uint64_t job, uint64_t role, uint64_t i, uint64_t address)
{
    H264Context *h = avc_thread(job)->dst;
    H264Picture **table[] = {&h->cur_pic_ptr, h->short_ref, h->long_ref, h->delayed_pic};
    table[role][i] = (H264Picture *)(uintptr_t)address;
    return true;
}
bool vvath_framing(uint64_t job, uint64_t *avc, uint64_t *length)
{
    const H264Context *h = avc_thread(job)->src;
    *avc = h->is_avc;
    *length = h->nal_length_size;
    return true;
}
bool vvath_set_framing(uint64_t job, uint64_t avc, uint64_t length)
{
    H264Context *h = avc_thread(job)->dst;
    h->is_avc = avc;
    h->nal_length_size = length;
    return true;
}
bool vvath_decoder(uint64_t job)
{
    AvcThreadPair *j = avc_thread(job);
    H264Context *h = j->dst;
    const H264Context *s = j->src;
    h->enable_er = s->enable_er;
    h->workaround_bugs = s->workaround_bugs;
    h->poc = s->poc;
    av_assert0(vive_avc_thread_bytes((const uint8_t *)s->last_pocs, sizeof(s->last_pocs),
                                     (uint8_t *)h->last_pocs, sizeof(h->last_pocs)));
    h->next_output_pic = s->next_output_pic;
    h->next_outputed_poc = s->next_outputed_poc;
    h->poc_offset = s->poc_offset;
    av_assert0(vive_avc_thread_bytes((const uint8_t *)s->mmco, sizeof(s->mmco),
                                     (uint8_t *)h->mmco, sizeof(h->mmco)));
    h->nb_mmco = s->nb_mmco;
    h->mmco_reset = s->mmco_reset;
    h->explicit_ref_marking = s->explicit_ref_marking;
    h->long_ref_count = s->long_ref_count;
    h->short_ref_count = s->short_ref_count;
    return true;
}
bool vvath_stream_recovery(uint64_t job)
{
    AvcThreadPair *j = avc_thread(job);
    j->dst->frame_recovered = j->src->frame_recovered;
    return true;
}
bool vvath_sei(uint64_t job, uint64_t *status)
{
    AvcThreadPair *j = avc_thread(job);
    *status = ff_h2645_sei_ctx_replace(&j->dst->sei.common, &j->src->sei.common);
    return true;
}
bool vvath_sei_build(uint64_t job)
{
    AvcThreadPair *j = avc_thread(job);
    j->dst->sei.common.unregistered.x264_build = j->src->sei.common.unregistered.x264_build;
    return true;
}
bool vvath_pending(uint64_t job, uint64_t *active, uint64_t *droppable)
{
    H264Context *h = avc_thread(job)->dst;
    *active = h->cur_pic_ptr != NULL;
    *droppable = h->droppable;
    return true;
}
bool vvath_marking(uint64_t job, uint64_t *result)
{
    *result = ff_h264_execute_ref_pic_marking(avc_thread(job)->dst);
    return true;
}
bool vvath_prev_poc(uint64_t job)
{
    H264POCContext *p = &avc_thread(job)->dst->poc;
    p->prev_poc_msb = p->poc_msb;
    p->prev_poc_lsb = p->poc_lsb;
    return true;
}
bool vvath_complete(uint64_t job)
{
    AvcThreadPair *j = avc_thread(job);
    j->dst->poc.prev_frame_num_offset = j->dst->poc.frame_num_offset;
    j->dst->poc.prev_frame_num = j->dst->poc.frame_num;
    j->dst->recovery_frame = j->src->recovery_frame;
    j->dst->non_gray = j->src->non_gray;
    return true;
}
static int avc_update_thread(AVCodecContext *dst, const AVCodecContext *src)
{
    AvcThreadPair pair = { dst->priv_data, src->priv_data };
    uint64_t status;
    av_assert0(vive_avc_thread_update((uintptr_t)&pair, dst == src, &status));
    return (int)status;
}
static int avc_update_user(AVCodecContext *dst, const AVCodecContext *src)
{
    AvcThreadPair pair = { dst->priv_data, src->priv_data };
    uint64_t status;
    av_assert0(vive_avc_thread_user((uintptr_t)&pair, &status));
    return (int)status;
}
