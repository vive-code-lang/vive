/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_SLICE_ADMISSION_LOCAL
#include VIVE_AVC_SLICE_ADMISSION_LOCAL
#else
#include <vive_avc_slice_admission.h>
#endif

typedef struct {
    H264Context *h;
    H264SliceContext *sl;
    const H2645NAL *nal;
} FFViveAvcSlice;

static inline FFViveAvcSlice *vvas_slice(uint64_t job)
{
    return (FFViveAvcSlice *)(uintptr_t)job;
}

#include "avc_slice_header_adapter.h"
#include "avc_slice_reference_adapter.h"

bool vvas_queue_begin(uint64_t job, uint64_t *first)
{
    FFViveAvcSlice *q = vvas_slice(job);
    *first = q->sl == q->h->slice_ctx && !q->h->current_slice;
    q->sl->gb = q->nal->gb;
    return true;
}

bool vvas_queue_header(uint64_t job, uint64_t *status)
{
    FFViveAvcSlice *q = vvas_slice(job);
    *status = h264_slice_header_parse(q->h, q->sl, q->nal);
    return true;
}

bool vvas_queue_coded(uint64_t job, uint64_t *redundant, uint64_t *address)
{
    H264SliceContext *sl = vvas_slice(job)->sl;
    *redundant = sl->redundant_pic_count;
    *address = sl->first_mb_addr;
    return true;
}

bool vvas_queue_clear_refs(uint64_t job)
{
    H264SliceContext *sl = vvas_slice(job)->sl;
    sl->ref_count[0] = sl->ref_count[1] = 0;
    return true;
}

bool vvas_queue_counts(uint64_t job, uint64_t *current, uint64_t *queued, uint64_t *finished)
{
    H264Context *h = vvas_slice(job)->h;
    *current = h->current_slice;
    *queued = h->nb_slice_ctx_queued;
    *finished = h->setup_finished;
    return true;
}

bool vvas_queue_pending(uint64_t job, uint64_t *status, uint64_t *explode)
{
    H264Context *h = vvas_slice(job)->h;
    *status = ff_h264_execute_decode_slices(h);
    *explode = !!(h->avctx->err_recognition & AV_EF_EXPLODE);
    return true;
}

bool vvas_queue_select_first(uint64_t job)
{
    FFViveAvcSlice *q = vvas_slice(job);
    FFSWAP(H264SliceContext, *q->h->slice_ctx, *q->sl);
    q->sl = q->h->slice_ctx;
    return true;
}

bool vvas_queue_picture(uint64_t job, uint64_t *present, uint64_t *shape, uint64_t *first,
                        uint64_t *drop, uint64_t *nal)
{
    H264Context *h = vvas_slice(job)->h;
    *present = !!h->cur_pic_ptr;
    *shape = h->picture_structure;
    *first = h->first_field;
    *drop = h->droppable;
    *nal = h->nal_unit_type;
    return true;
}

bool vvas_queue_field_end(uint64_t job, uint64_t *status)
{
    H264Context *h = vvas_slice(job)->h;
    *status = ff_h264_field_end(h, h->slice_ctx, 1);
    return true;
}

bool vvas_queue_progress(uint64_t job, uint64_t field)
{
    ff_thread_report_progress(&vvas_slice(job)->h->cur_pic_ptr->tf, INT_MAX, field);
    return true;
}

bool vvas_queue_release(uint64_t job)
{
    vvas_slice(job)->h->cur_pic_ptr = NULL;
    return true;
}

bool vvas_queue_discard(uint64_t job, uint64_t *level, uint64_t *reference, uint64_t *kind,
                        uint64_t *recovery)
{
    FFViveAvcSlice *q = vvas_slice(job);
    *level = q->h->avctx->skip_frame;
    *reference = q->h->nal_ref_idc;
    *kind = q->sl->slice_type_nos;
    *recovery = q->h->sei.recovery_point.recovery_frame_cnt;
    return true;
}

bool vvas_queue_params(uint64_t job, uint64_t *previous, uint64_t *next, uint64_t *previous8,
                       uint64_t *next8, uint64_t *active, uint64_t *selected)
{
    FFViveAvcSlice *q = vvas_slice(job);
    const PPS *a = q->h->ps.pps, *b = q->h->ps.pps_list[q->sl->pps_id];
    *previous = a->sps_id;
    *next = b->sps_id;
    *previous8 = a->transform_8x8_mode;
    *next8 = b->transform_8x8_mode;
    *active = (uintptr_t)q->h->ps.sps;
    *selected = (uintptr_t)b->sps;
    return true;
}

bool vvas_queue_field_start(uint64_t job, uint64_t first, uint64_t *status)
{
    FFViveAvcSlice *q = vvas_slice(job);
    *status = h264_field_start(q->h, q->sl, q->nal, first);
    return true;
}

bool vvas_queue_field_inputs(uint64_t job, uint64_t *expected, uint64_t *actual, uint64_t *drop,
                             uint64_t *reference)
{
    FFViveAvcSlice *q = vvas_slice(job);
    *expected = q->h->picture_structure;
    *actual = q->sl->picture_structure;
    *drop = q->h->droppable;
    *reference = q->nal->ref_idc;
    return true;
}

bool vvas_queue_init(uint64_t job, uint64_t *status)
{
    FFViveAvcSlice *q = vvas_slice(job);
    *status = h264_slice_init(q->h, q->sl, q->nal);
    return true;
}

bool vvas_queue_append(uint64_t job)
{
    vvas_slice(job)->h->nb_slice_ctx_queued++;
    return true;
}

bool vvas_queue_notice(uint64_t job, uint64_t kind, uint64_t a, uint64_t b)
{
    AVCodecContext *avctx = vvas_slice(job)->h->avctx;
    switch (kind) {
    case 0: av_log(avctx, AV_LOG_ERROR, "Too many fields\n"); break;
    case 1: av_log(avctx, AV_LOG_WARNING, "Broken frame packetizing\n"); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "PPS changed between slices\n"); break;
    case 3: av_log(avctx, AV_LOG_ERROR, "SPS changed in the middle of the frame\n"); break;
    case 4: av_log(avctx, AV_LOG_ERROR, "Changing field mode (%d -> %d) between slices is not allowed\n", (int)a, (int)b); break;
    case 5: av_log(avctx, AV_LOG_ERROR, "unset cur_pic_ptr on slice %d\n", (int)a); break;
    }
    return true;
}

int ff_h264_queue_decode_slice(H264Context *h, const H2645NAL *nal)
{
    FFViveAvcSlice q = { h, h->slice_ctx + h->nb_slice_ctx_queued, nal };
    uint64_t status;
    return vive_avc_queue_slice((uintptr_t)&q, AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_INVALIDDATA;
}

int ff_h264_get_slice_type(const H264SliceContext *sl)
{
    uint64_t type;
    return vive_avc_slice_type_index(sl->slice_type, AVERROR_INVALIDDATA, &type) ? (int)type : AVERROR_INVALIDDATA;
}
