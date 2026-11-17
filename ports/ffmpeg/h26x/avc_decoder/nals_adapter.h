/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "nals_api.h"
#include "bit_context.h"

/* The packet splitter and hardware decoder may retain FFmpeg-owned packet
 * storage. Only framing inspection borrows the Surface byte view. */
typedef struct AVCNalInput {
    AVBufferRef *ref;
    const uint8_t *data;
    int size;
} AVCNalInput;

static void idr(H264Context *h);
static void debug_green_metadata(const H264SEIGreenMetaData *metadata, void *logctx);
static H264Context *vnd_ctx(uint64_t h)  { return (H264Context *)(uintptr_t)h; }
static H2645NAL *vnd_unit(uint64_t n)    { return (H2645NAL *)(uintptr_t)n; }
static AVCNalInput *vnd_input(uint64_t p) { return (AVCNalInput *)(uintptr_t)p; }

#define VND_FIELD(name, member)                                      \
    bool name(uint64_t ctx, uint64_t *value)                         \
    { H264Context *h = vnd_ctx(ctx); *value = (member); return true; }
VND_FIELD(vnd_count, h->pkt.nb_nals)
VND_FIELD(vnd_explode, !!(h->avctx->err_recognition & AV_EF_EXPLODE))
VND_FIELD(vnd_threaded, !!(h->avctx->active_thread_type & FF_THREAD_FRAME))
VND_FIELD(vnd_skip, (uint32_t)h->avctx->skip_frame)
VND_FIELD(vnd_setup_done, h->setup_finished)
VND_FIELD(vnd_hardware, h->avctx->hwaccel != NULL)
VND_FIELD(vnd_hw_params_available, !!FF_HW_HAS_CB(h->avctx, decode_params))
#undef VND_FIELD

bool vnd_begin(uint64_t ctx)
{
    H264Context *h = vnd_ctx(ctx);
    h->has_slice = h->nal_unit_type = 0;
    return true;
}
bool vnd_clear_slices(uint64_t ctx) { vnd_ctx(ctx)->current_slice = 0; return true; }
bool vnd_clear_picture(uint64_t ctx)
{
    H264Context *h = vnd_ctx(ctx);
    h->cur_pic_ptr = NULL;
    ff_h264_sei_uninit(&h->sei);
    return true;
}
bool vnd_split(uint64_t ctx, uint64_t packet, uint64_t mode, uint64_t *rc)
{
    H264Context *h = vnd_ctx(ctx);
    const AVCNalInput *p = vnd_input(packet);
    h->is_avc = mode;
    *rc = (uint32_t)ff_h2645_packet_split(&h->pkt, p->data, p->size, h->avctx, h->nal_length_size,
                                          h->avctx->codec_id, !!h->is_avc * H2645_FLAG_IS_NALFF);
    return true;
}
bool vnd_nal(uint64_t ctx, uint64_t index, uint64_t *token, uint64_t *kind, uint64_t *ref)
{
    H2645NAL *n = &vnd_ctx(ctx)->pkt.nals[index];
    *token = (uintptr_t)n;
    *kind = n->type;
    *ref = n->ref_idc;
    return true;
}
bool vnd_prefix(uint64_t token, uint64_t *rc, uint64_t *first, uint64_t *coded)
{
    const H2645NAL *n = vnd_unit(token);
    GetBitContext gb;
    int r = init_get_bits8(&gb, n->data + 1, n->size - 1);
    *rc = (uint32_t)r;
    if (r < 0) {
        *first = *coded = 0;
        return true;
    }
    FFViveH26xBits b = ff_vive_h26x_bits(&gb);
    return vive_avc_nal_prefix(b.data, b.bytes, b.limit, first, coded);
}
bool vnd_intra_only(uint64_t ctx, uint64_t v) { vnd_ctx(ctx)->picture_intra_only = v; return true; }

static int avc_last_needed(H264Context *h)
{
    uint64_t r;
    return vive_avc_nal_last_needed((uintptr_t)h, h->pkt.nb_nals, &r) ? (int32_t)r : AVERROR_BUG;
}
bool vnd_needed(uint64_t ctx, uint64_t *rc) { *rc = (uint32_t)avc_last_needed(vnd_ctx(ctx)); return true; }
bool vnd_current(uint64_t ctx, uint64_t ref, uint64_t kind)
{
    H264Context *h = vnd_ctx(ctx);
    h->nal_ref_idc = ref;
    h->nal_unit_type = kind;
    return true;
}
bool vnd_leading_byte(uint64_t n, uint64_t *v) { *v = vnd_unit(n)->data[1]; return true; }
bool vnd_invalid_idr(uint64_t ctx) { vnd_ctx(ctx)->next_outputed_poc = INT_MIN; return true; }
bool vnd_idr(uint64_t ctx) { idr(vnd_ctx(ctx)); return true; }
bool vnd_recovery(uint64_t ctx) { vnd_ctx(ctx)->has_recovery_point = 1; return true; }
bool vnd_has_slice(uint64_t ctx) { vnd_ctx(ctx)->has_slice = 1; return true; }
bool vnd_queue(uint64_t ctx, uint64_t n, uint64_t *rc)
{
    *rc = (uint32_t)ff_h264_queue_decode_slice(vnd_ctx(ctx), vnd_unit(n));
    return true;
}
bool vnd_clear_queued_refs(uint64_t ctx)
{
    H264Context *h = vnd_ctx(ctx);
    H264SliceContext *sl = &h->slice_ctx[h->nb_slice_ctx_queued];
    sl->ref_count[0] = sl->ref_count[1] = 0;
    return true;
}
bool vnd_slice_state(uint64_t ctx, uint64_t *number, uint64_t *setup, uint64_t *pic)
{
    H264Context *h = vnd_ctx(ctx);
    *number = h->current_slice;
    *setup = h->setup_finished;
    *pic = h->cur_pic_ptr != NULL;
    return true;
}
bool vnd_finish_setup(uint64_t ctx)
{
    H264Context *h = vnd_ctx(ctx);
    ff_thread_finish_setup(h->avctx);
    h->setup_finished = 1;
    return true;
}
bool vnd_start_frame(uint64_t ctx, uint64_t packet, uint64_t *rc)
{
    H264Context *h = vnd_ctx(ctx);
    const AVCNalInput *p = vnd_input(packet);
    *rc = (uint32_t)FF_HW_CALL(h->avctx, start_frame, p->ref, p->data, p->size);
    return true;
}
bool vnd_queue_depth(uint64_t ctx, uint64_t *used, uint64_t *contexts, uint64_t *hw)
{
    H264Context *h = vnd_ctx(ctx);
    *used = h->nb_slice_ctx_queued;
    *contexts = h->nb_slice_ctx;
    *hw = h->avctx->hwaccel != NULL;
    return true;
}
bool vnd_hw_slice(uint64_t ctx, uint64_t token, uint64_t *rc)
{
    H264Context *h = vnd_ctx(ctx);
    H2645NAL *n = vnd_unit(token);
    *rc = (uint32_t)FF_HW_CALL(h->avctx, decode_slice, n->raw_data, n->raw_size);
    h->nb_slice_ctx_queued = 0;
    return true;
}
bool vnd_execute(uint64_t ctx, uint64_t *rc)
{
    *rc = (uint32_t)ff_h264_execute_decode_slices(vnd_ctx(ctx));
    return true;
}
bool vnd_sei(uint64_t ctx, uint64_t token, uint64_t *rc)
{
    H264Context *h = vnd_ctx(ctx);
    *rc = (uint32_t)ff_h264_sei_decode(&h->sei, &vnd_unit(token)->gb, &h->ps, h->avctx);
    return true;
}
bool vnd_sei_state(uint64_t ctx, uint64_t *recovered, uint64_t *frame, uint64_t *debug)
{
    H264Context *h = vnd_ctx(ctx);
    *recovered = h->has_recovery_point;
    *frame = (uint32_t)h->sei.recovery_point.recovery_frame_cnt;
    *debug = !!(h->avctx->debug & FF_DEBUG_GREEN_MD);
    return true;
}
bool vnd_green(uint64_t ctx)
{
    H264Context *h = vnd_ctx(ctx);
    debug_green_metadata(&h->sei.green_metadata, h->avctx);
    return true;
}
bool vnd_hw_params(uint64_t ctx, uint64_t token, uint64_t *rc)
{
    H264Context *h = vnd_ctx(ctx);
    H2645NAL *n = vnd_unit(token);
    *rc = (uint32_t)FF_HW_CALL(h->avctx, decode_params, n->type, n->raw_data, n->raw_size);
    return true;
}
bool vnd_sps_copy(uint64_t ctx, uint64_t token, uint64_t raw, uint64_t *rc)
{
    H264Context *h = vnd_ctx(ctx);
    H2645NAL *n = vnd_unit(token);
    GetBitContext gb = n->gb;
    if (raw)
        init_get_bits8(&gb, n->raw_data + 1, n->raw_size - 1);
    *rc = (uint32_t)ff_h264_decode_seq_parameter_set(&gb, h->avctx, &h->ps, 0);
    return true;
}
bool vnd_sps_tolerant(uint64_t ctx, uint64_t n)
{
    H264Context *h = vnd_ctx(ctx);
    ff_h264_decode_seq_parameter_set(&vnd_unit(n)->gb, h->avctx, &h->ps, 1);
    return true;
}
bool vnd_pps(uint64_t ctx, uint64_t token, uint64_t *rc)
{
    H264Context *h = vnd_ctx(ctx);
    H2645NAL *n = vnd_unit(token);
    *rc = (uint32_t)ff_h264_decode_picture_parameter_set(&n->gb, h->avctx, &h->ps, n->size_bits);
    return true;
}
bool vnd_report(uint64_t ctx, uint64_t token, uint64_t what)
{
    AVCodecContext *avctx = vnd_ctx(ctx)->avctx;
    switch (what) {
    case 0: av_log(avctx, AV_LOG_ERROR, "Invalid zero-sized VCL NAL unit\n"); break;
    case 1: av_log(avctx, AV_LOG_ERROR, "Error splitting the input into NAL units.\n"); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "Invalid inter IDR frame\n"); break;
    case 3: avpriv_request_sample(avctx, "data partitioning"); break;
    case 4: avpriv_request_sample(avctx, "Late SEI"); break;
    case 5: av_log(avctx, AV_LOG_DEBUG, "SPS decoding failure, trying again with the complete NAL\n"); break;
    case 6: av_log(avctx, AV_LOG_DEBUG, "Unknown NAL code: %d (%d bits)\n",
                   vnd_unit(token)->type, vnd_unit(token)->size_bits); break;
    case 7: av_log(avctx, AV_LOG_ERROR, "decode_slice_header error\n"); break;
    }
    return true;
}
bool vnd_decode_state(uint64_t ctx, uint64_t *error, uint64_t *pic)
{
    H264Context *h = vnd_ctx(ctx);
    *error = h->er.error_occurred;
    *pic = h->cur_pic_ptr != NULL;
    return true;
}
bool vnd_add_flags(uint64_t ctx, uint64_t flags)
{
    H264Picture *p = vnd_ctx(ctx)->cur_pic_ptr;
    if (p->decode_error_flags)
        atomic_fetch_or_explicit((atomic_int *)p->decode_error_flags, flags, memory_order_relaxed);
    else
        p->f->decode_error_flags |= flags;
    return true;
}
bool vnd_er_state(uint64_t ctx, uint64_t *enabled, uint64_t *field, uint64_t *slices)
{
    H264Context *h = vnd_ctx(ctx);
    *enabled = CONFIG_ERROR_RESILIENCE && h->enable_er;
    *field = FIELD_PICTURE(h);
    *slices = h->current_slice;
    return true;
}
bool vnd_er_refs(uint64_t ctx, uint64_t *last, uint64_t *l0, uint64_t *l1)
{
    H264Context *h = vnd_ctx(ctx);
    *last = h->last_pic_for_ec.f->buf[0] != NULL;
    *l0 = h->slice_ctx->ref_count[0];
    *l1 = h->slice_ctx->ref_count[1];
    return true;
}
bool vnd_er_current(uint64_t ctx)
{
#if CONFIG_ERROR_RESILIENCE
    H264Context *h = vnd_ctx(ctx);
    ff_h264_set_erpic(&h->er.cur_pic, h->cur_pic_ptr);
#endif
    return true;
}
bool vnd_er_last(uint64_t ctx, uint64_t source)
{
#if CONFIG_ERROR_RESILIENCE
    H264Context *h = vnd_ctx(ctx);
    H264Ref *ref = &h->slice_ctx->ref_list[0][0];
    if (source == 2) {
        H264Picture *p = &h->last_pic_for_ec;
        ff_h264_set_erpic(&h->er.last_pic, p);
        ref->parent = p;
        memcpy(ref->data, p->f->data, sizeof(ref->data));
        memcpy(ref->linesize, p->f->linesize, sizeof(ref->linesize));
        ref->reference = p->reference;
    } else {
        ff_h264_set_erpic(&h->er.last_pic, source ? ref->parent : NULL);
    }
#endif
    return true;
}
bool vnd_er_next(uint64_t ctx)
{
#if CONFIG_ERROR_RESILIENCE
    H264Context *h = vnd_ctx(ctx);
    ff_h264_set_erpic(&h->er.next_pic, h->slice_ctx->ref_list[1][0].parent);
#endif
    return true;
}
bool vnd_er_frame_end(uint64_t ctx, uint64_t *flags)
{
    int error = 0;
#if CONFIG_ERROR_RESILIENCE
    ff_er_frame_end(&vnd_ctx(ctx)->er, &error);
#endif
    *flags = (uint32_t)error;
    return true;
}
bool vnd_er_clear_last(uint64_t ctx)
{
    H264Ref *ref = &vnd_ctx(ctx)->slice_ctx->ref_list[0][0];
    memset(ref, 0, sizeof(*ref));
    return true;
}
bool vnd_progress_state(uint64_t ctx, uint64_t *pic, uint64_t *droppable, uint64_t *slice)
{
    H264Context *h = vnd_ctx(ctx);
    *pic = h->cur_pic_ptr != NULL;
    *droppable = h->droppable;
    *slice = h->has_slice;
    return true;
}
bool vnd_progress(uint64_t ctx)
{
    H264Context *h = vnd_ctx(ctx);
    ff_thread_report_progress(&h->cur_pic_ptr->tf, INT_MAX, h->picture_structure == PICT_BOTTOM_FIELD);
    return true;
}

static int avc_decode_nals(H264Context *h, AVBufferRef *ref, const uint8_t *buf, int size)
{
    AVCNalInput input = { .ref = ref, .data = buf, .size = size };
    uint64_t rc;
    return vive_avc_decode_nals(buf, size, (uintptr_t)h, (uintptr_t)&input,
                                !!(h->avctx->flags2 & AV_CODEC_FLAG2_CHUNKS),
                                h->first_field, h->nal_length_size, h->is_avc, &rc)
           ? (int32_t)rc : AVERROR_BUG;
}
