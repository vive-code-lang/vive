/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_storage.h"
#include "libavutil/intreadwrite.h"

static void free_buffers(VP9Context *s);
static void vp9_frame_replace(VP9Frame *dst, const VP9Frame *src);

typedef struct VP9StorageFrame {
    AVCodecContext *avctx;
    VP9Frame *frame;
} VP9StorageFrame;

typedef struct VP9StorageTransfer {
    VP9Context *dst, *src;
} VP9StorageTransfer;

typedef struct VP9StorageParams {
    VP9Context *s;
    AVFrame *frame;
    AVVideoEncParams *parameters;
} VP9StorageParams;

bool ff_vive_vp9_acquire_pixels(uint64_t handle, uint64_t *status)
{
    VP9StorageFrame *job = (VP9StorageFrame *)(uintptr_t)handle;
    *status = (uint32_t)ff_progress_frame_get_buffer(job->avctx, &job->frame->tf, AV_GET_BUFFER_FLAG_REF);
    return true;
}

bool ff_vive_vp9_resize_pool(uint64_t handle, uint64_t cells, uint64_t bytes, uint64_t *status)
{
    const VP9StorageFrame *job = (const VP9StorageFrame *)(uintptr_t)handle;
    VP9Context *s = job->avctx->priv_data;
    av_refstruct_pool_uninit(&s->frame_extradata_pool);
    s->frame_extradata_pool = av_refstruct_pool_alloc(bytes, AV_REFSTRUCT_POOL_FLAG_ZERO_EVERY_TIME);
    s->frame_extradata_pool_size = s->frame_extradata_pool ? cells : 0;
    *status = s->frame_extradata_pool ? 0 : (uint32_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_vp9_acquire_maps(uint64_t handle, uint64_t mv_offset, uint64_t *status)
{
    VP9StorageFrame *job = (VP9StorageFrame *)(uintptr_t)handle;
    VP9Context *s = job->avctx->priv_data;
    VP9Frame *f = job->frame;
    f->extradata = av_refstruct_pool_get(s->frame_extradata_pool);
    if (f->extradata) {
        f->segmentation_map = f->extradata;
        f->mv = (VP9mvrefPair *)(f->segmentation_map + mv_offset);
    }
    *status = f->extradata ? 0 : (uint32_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_vp9_acquire_private(uint64_t handle, uint64_t *status)
{
    VP9StorageFrame *job = (VP9StorageFrame *)(uintptr_t)handle;
    *status = (uint32_t)ff_hwaccel_frame_priv_alloc(job->avctx, &job->frame->hwaccel_picture_private);
    return true;
}

bool ff_vive_vp9_undo_acquire(uint64_t handle)
{
    VP9StorageFrame *job = (VP9StorageFrame *)(uintptr_t)handle;
    vp9_frame_unref(job->frame);
    return true;
}

bool ff_vive_vp9_discard_tile(uint64_t handle, uint64_t index)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    vp9_tile_data_free(&s->td[index]);
    return true;
}

bool ff_vive_vp9_reset_storage_dsp(uint64_t handle, uint64_t bitexact)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    ff_vp9dsp_init(&s->dsp, s->s.h.bpp, bitexact);
    ff_videodsp_init(&s->vdsp, s->s.h.bpp);
    s->last_bpp = s->s.h.bpp;
    return true;
}

static int vp9_resize_workspace(AVCodecContext *avctx, int width, int height, int changed)
{
    VP9Context *s = avctx->priv_data;
    uint8_t offsets[17 * sizeof(uint64_t)];
    uint64_t cols, rows, sw, sh, bytes, result;
    av_assert0(vive_vp9_context_layout(offsets, sizeof(offsets), width, height, s->bytesperpixel,
               avctx->active_thread_type == FF_THREAD_SLICE, sizeof(*s->above_mv_ctx), sizeof(*s->lflvl),
               !!s->intra_pred_data[0], s->cols, s->rows, s->pix_fmt == s->last_fmt,
               &cols, &rows, &sw, &sh, &bytes));
    if (!bytes)
        return changed;
    s->last_fmt = s->pix_fmt;
    s->cols = cols;
    s->rows = rows;
    s->sb_cols = sw;
    s->sb_rows = sh;
    av_freep(&s->intra_pred_data[0]);
    uint8_t *base = av_malloc(bytes);
    if (!base)
        return AVERROR(ENOMEM);
#define REGION(i) (base + AV_RL64(offsets + (i) * sizeof(uint64_t)))
    s->intra_pred_data[0]    = REGION(0);
    s->intra_pred_data[1]    = REGION(1);
    s->intra_pred_data[2]    = REGION(2);
    s->above_y_nnz_ctx       = REGION(3);
    s->above_mode_ctx        = REGION(4);
    s->above_mv_ctx          = (VP9mv (*)[2])REGION(5);
    s->above_uv_nnz_ctx[0]   = REGION(6);
    s->above_uv_nnz_ctx[1]   = REGION(7);
    s->above_partition_ctx   = REGION(8);
    s->above_skip_ctx        = REGION(9);
    s->above_txfm_ctx        = REGION(10);
    s->above_segpred_ctx     = REGION(11);
    s->above_intra_ctx       = REGION(12);
    s->above_comp_ctx        = REGION(13);
    s->above_ref_ctx         = REGION(14);
    s->above_filter_ctx      = REGION(15);
    s->lflvl                 = (VP9Filter *)REGION(16);
#undef REGION
    av_assert0(vive_vp9_activate_workspace((uintptr_t)s, s->td ? s->active_tile_cols : 0,
               s->s.h.bpp, s->last_bpp, avctx->flags & AV_CODEC_FLAG_BITEXACT, changed, &result));
    return result;
}

bool ff_vive_vp9_allocate_tile(uint64_t handle, uint64_t index, uint64_t blocks, uint64_t descriptors,
                               uint64_t y, uint64_t uv, uint64_t ends, uint64_t uv_ends, uint64_t *status)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    VP9TileData *td = &s->td[index];
    td->b_base = av_malloc_array(blocks, sizeof(*td->b_base));
    td->block_base = av_mallocz(y + 2 * uv + ends + 2 * uv_ends);
    if (!td->b_base || !td->block_base) {
        *status = (uint32_t)AVERROR(ENOMEM);
        return true;
    }
    uint8_t *p = (uint8_t *)td->block_base + y;
    td->uvblock_base[0] = (int16_t *)p;
    td->uvblock_base[1] = (int16_t *)(p + uv);
    td->eob_base = p + 2 * uv;
    td->uveob_base[0] = td->eob_base + ends;
    td->uveob_base[1] = td->uveob_base[0] + uv_ends;
    if (descriptors)
        td->block_structure = av_malloc_array(descriptors, sizeof(*td->block_structure));
    *status = descriptors && !td->block_structure ? (uint32_t)AVERROR(ENOMEM) : 0;
    return true;
}

bool ff_vive_vp9_record_storage_pass(uint64_t handle, uint64_t two_pass)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    s->block_alloc_using_2pass = two_pass;
    return true;
}

bool ff_vive_vp9_clear_working_picture(uint64_t handle, uint64_t index)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    vp9_frame_unref(&s->s.frames[index]);
    return true;
}

bool ff_vive_vp9_clear_map_pool(uint64_t handle)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    av_refstruct_pool_uninit(&s->frame_extradata_pool);
    return true;
}

bool ff_vive_vp9_clear_reference(uint64_t handle, uint64_t index)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    ff_progress_frame_unref(&s->s.refs[index]);
    return true;
}

bool ff_vive_vp9_clear_next_reference(uint64_t handle, uint64_t index)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    ff_progress_frame_unref(&s->next_refs[index]);
    return true;
}

bool ff_vive_vp9_clear_archived_picture(uint64_t handle, uint64_t index)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    vp9_frame_unref(&s->s.ref_frames[index]);
    return true;
}

bool ff_vive_vp9_discard_workspace(uint64_t handle)
{
    free_buffers((VP9Context *)(uintptr_t)handle);
    return true;
}

bool ff_vive_vp9_discard_workers(uint64_t handle)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    av_freep(&s->td);
    return true;
}

bool ff_vive_vp9_open_progress(uint64_t handle, uint64_t *status)
{
#if HAVE_THREADS
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)handle;
    *status = (uint32_t)ff_pthread_init(avctx->priv_data, vp9_context_offsets);
#else
    *status = 0;
#endif
    return true;
}

bool ff_vive_vp9_close_progress(uint64_t handle)
{
#if HAVE_THREADS
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    av_freep(&s->entries);
    ff_pthread_free(s, vp9_context_offsets);
#endif
    return true;
}

bool ff_vive_vp9_open_frame_parser(uint64_t handle, uint64_t *status)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)handle;
    VP9Context *s = avctx->priv_data;
    s->last_bpp = 0;
    s->s.h.filter.sharpness = -1;
    *status = (uint32_t)ff_cbs_init(&s->cbc, AV_CODEC_ID_VP9, avctx);
    return true;
}

bool ff_vive_vp9_close_frame_parser(uint64_t handle)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    av_refstruct_unref(&s->header_ref);
    ff_cbs_fragment_free(&s->current_frag);
    ff_cbs_close(&s->cbc);
    return true;
}

bool ff_vive_vp9_flush_frame_parser(uint64_t handle)
{
    VP9Context *s = (VP9Context *)(uintptr_t)handle;
    ff_cbs_fragment_reset(&s->current_frag);
    ff_cbs_flush(s->cbc);
    return true;
}

bool ff_vive_vp9_flush_hardware(uint64_t handle)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)handle;
    if (FF_HW_HAS_CB(avctx, flush))
        FF_HW_SIMPLE_CALL(avctx, flush);
    return true;
}

bool ff_vive_vp9_sync_working_picture(uint64_t handle, uint64_t index)
{
    VP9StorageTransfer *job = (VP9StorageTransfer *)(uintptr_t)handle;
    vp9_frame_replace(&job->dst->s.frames[index], &job->src->s.frames[index]);
    return true;
}

bool ff_vive_vp9_inherit_next_reference(uint64_t handle, uint64_t index)
{
    VP9StorageTransfer *job = (VP9StorageTransfer *)(uintptr_t)handle;
    ff_progress_frame_replace(&job->dst->s.refs[index], &job->src->next_refs[index]);
    return true;
}

bool ff_vive_vp9_inherit_pool_header(uint64_t handle)
{
    VP9StorageTransfer *job = (VP9StorageTransfer *)(uintptr_t)handle;
    av_refstruct_replace(&job->dst->frame_extradata_pool, job->src->frame_extradata_pool);
    job->dst->frame_extradata_pool_size = job->src->frame_extradata_pool_size;
    av_refstruct_replace(&job->dst->header_ref, job->src->header_ref);
    return true;
}

bool ff_vive_vp9_sync_archived_picture(uint64_t handle, uint64_t index)
{
    VP9StorageTransfer *job = (VP9StorageTransfer *)(uintptr_t)handle;
    vp9_frame_replace(&job->dst->s.ref_frames[index], &job->src->s.ref_frames[index]);
    return true;
}

/* The decoded header, prediction models and geometry cross a frame-thread
 * handoff. Scratch, progress state and pixel-format allocation stay local. */
bool ff_vive_vp9_inherit_codec_state(uint64_t handle)
{
    VP9StorageTransfer *job = (VP9StorageTransfer *)(uintptr_t)handle;
    VP9Context *s = job->dst;
    const VP9Context *src = job->src;
    s->frame_header = src->frame_header;
    memcpy(s->cbc->priv_data, src->cbc->priv_data, sizeof(CodedBitstreamVP9Context));

    s->s.h.invisible = src->s.h.invisible;
    s->s.h.keyframe = src->s.h.keyframe;
    s->s.h.intraonly = src->s.h.intraonly;
    s->ss_v = src->ss_v;
    s->ss_h = src->ss_h;
    s->s.h.segmentation.enabled = src->s.h.segmentation.enabled;
    s->s.h.segmentation.update_map = src->s.h.segmentation.update_map;
    s->s.h.segmentation.absolute_vals = src->s.h.segmentation.absolute_vals;
    s->bytesperpixel = src->bytesperpixel;
    s->gf_fmt = src->gf_fmt;
    s->w = src->w;
    s->h = src->h;
    s->s.h.bpp = src->s.h.bpp;
    s->bpp_index = src->bpp_index;
    s->pix_fmt = src->pix_fmt;
    memcpy(&s->prob_ctx, &src->prob_ctx, sizeof(s->prob_ctx));
    memcpy(&s->s.h.lf_delta, &src->s.h.lf_delta, sizeof(s->s.h.lf_delta));
    memcpy(&s->s.h.segmentation.feat, &src->s.h.segmentation.feat,
           sizeof(s->s.h.segmentation.feat));
    return true;
}

bool ff_vive_vp9_count_tile_descriptors(uint64_t handle, uint64_t tile, uint64_t *count)
{
    const VP9StorageParams *job = (const VP9StorageParams *)(uintptr_t)handle;
    *count = job->s->td[tile].nb_block_structure;
    return true;
}

bool ff_vive_vp9_create_frame_parameters(uint64_t handle, uint64_t blocks, uint64_t *status)
{
    VP9StorageParams *job = (VP9StorageParams *)(uintptr_t)handle;
    const VP9BitstreamHeader *h = &job->s->s.h;
    job->parameters = av_video_enc_params_create_side_data(job->frame, AV_VIDEO_ENC_PARAMS_VP9, blocks);
    if (job->parameters) {
        AVVideoEncParams *p = job->parameters;
        p->qp = h->yac_qi;
        p->delta_qp[0][0] = h->ydc_qdelta;
        p->delta_qp[1][0] = p->delta_qp[2][0] = h->uvdc_qdelta;
        p->delta_qp[1][1] = p->delta_qp[2][1] = h->uvac_qdelta;
    }
    *status = job->parameters ? 0 : (uint32_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_vp9_read_descriptor(uint64_t handle, uint64_t tile, uint64_t index,
                                 uint64_t *row, uint64_t *col, uint64_t *lx, uint64_t *ly)
{
    const VP9StorageParams *job = (const VP9StorageParams *)(uintptr_t)handle;
    const VP9TileData *td = &job->s->td[tile];
    *row = td->block_structure[index].row;
    *col = td->block_structure[index].col;
    *lx  = td->block_structure[index].block_size_idx_x;
    *ly  = td->block_structure[index].block_size_idx_y;
    return true;
}

bool ff_vive_vp9_store_block_parameters(uint64_t handle, uint64_t index, uint64_t x, uint64_t y,
                                        uint64_t width, uint64_t height, uint64_t delta)
{
    VP9StorageParams *job = (VP9StorageParams *)(uintptr_t)handle;
    AVVideoBlockParams *b = av_video_enc_params_block(job->parameters, index);
    b->src_x = x;
    b->src_y = y;
    b->w = width;
    b->h = height;
    b->delta_qp = (int32_t)(uint32_t)delta;
    return true;
}
