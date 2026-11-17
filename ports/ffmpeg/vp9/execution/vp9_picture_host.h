/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_execution.h"

typedef struct VP9PictureSession {
    AVCodecContext *avctx;
    VP9Context *s;
    AVPacket *packet;
    AVFrame *output;
    int *got_frame;
} VP9PictureSession;

static inline VP9PictureSession *vp9_picture(uint64_t job)
{
    return (VP9PictureSession *)(uintptr_t)job;
}

bool ff_vive_vp9_read_packet(uint64_t job, uint64_t *rc)
{
    VP9PictureSession *f = vp9_picture(job);
    *rc = (int64_t)ff_cbs_read_packet(f->s->cbc, &f->s->current_frag, f->packet);
    return true;
}

bool ff_vive_vp9_read_header(uint64_t job, uint64_t *bytes, uint64_t *reference)
{
    VP9PictureSession *f = vp9_picture(job);
    CodedBitstreamUnit *unit = &f->s->current_frag.units[0];
    VP9RawFrame *raw = unit->content;
    int ref = 0;
    av_refstruct_replace(&f->s->header_ref, unit->content_ref);
    f->s->frame_header = &raw->header;
    *bytes = (int64_t)decode_frame_header(f->avctx, f->packet->data, f->packet->size, &ref);
    *reference = ref;
    return true;
}

bool ff_vive_vp9_picture_flags(uint64_t job, uint64_t *key, uint64_t *intra, uint64_t *resilient,
                              uint64_t *lossless, uint64_t *hidden, uint64_t *refresh, uint64_t *parallel,
                              uint64_t *mask, uint64_t *rows, uint64_t *active, uint64_t *columns, uint64_t *hardware)
{
    const VP9PictureSession *f = vp9_picture(job);
    const VP9Context *s = f->s;
    *key = s->s.h.keyframe;
    *intra = s->s.h.intraonly;
    *resilient = s->s.h.errorres;
    *lossless = s->s.h.lossless;
    *hidden = s->s.h.invisible;
    *refresh = s->s.h.refreshctx;
    *parallel = s->s.h.parallelmode;
    *mask = s->s.h.refreshrefmask;
    *rows = s->sb_rows;
    *active = s->active_tile_cols;
    *columns = s->s.h.tiling.tile_cols;
    *hardware = !!f->avctx->hwaccel;
    return true;
}

bool ff_vive_vp9_fragment_done(uint64_t job)
{
    ff_cbs_fragment_reset(&vp9_picture(job)->s->current_frag);
    return true;
}

bool ff_vive_vp9_picture_diagnostic(uint64_t job, uint64_t kind, uint64_t reference)
{
    AVCodecContext *avctx = vp9_picture(job)->avctx;
    switch (kind) {
    case 0: av_log(avctx, AV_LOG_ERROR, "Failed to read frame header.\n"); break;
    case 1: av_log(avctx, AV_LOG_ERROR, "Requested reference %d not available\n", (int)reference); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "Failed to allocate block buffers\n"); break;
    case 3:
        av_log(avctx, AV_LOG_ERROR, "Failed to decode tile data\n");
        vp9_picture(job)->s->td->error_info = 0;
        break;
    }
    return true;
}

bool ff_vive_vp9_has_reference(uint64_t job, uint64_t slot, uint64_t *available)
{
    *available = !!vp9_picture(job)->s->s.refs[slot].f;
    return true;
}

bool ff_vive_vp9_stage_ref(uint64_t job, uint64_t i, uint64_t current)
{
    VP9Context *s = vp9_picture(job)->s;
    ff_progress_frame_replace(&s->next_refs[i], current ? &s->s.frames[CUR_FRAME].tf : &s->s.refs[i]);
    return true;
}

bool ff_vive_vp9_publish_ref(uint64_t job, uint64_t i)
{
    VP9Context *s = vp9_picture(job)->s;
    ff_progress_frame_replace(&s->s.refs[i], &s->next_refs[i]);
    return true;
}

bool ff_vive_vp9_hw_ref(uint64_t job, uint64_t i, uint64_t current)
{
    VP9Context *s = vp9_picture(job)->s;
    vp9_frame_replace(&s->s.ref_frames[i], current ? &s->s.frames[CUR_FRAME] : &s->s.ref_frames[i]);
    return true;
}

bool ff_vive_vp9_setup_done(uint64_t job)
{
    ff_thread_finish_setup(vp9_picture(job)->avctx);
    return true;
}

bool ff_vive_vp9_await_existing(uint64_t job, uint64_t ref)
{
    ff_progress_frame_await(&vp9_picture(job)->s->s.refs[ref], INT_MAX);
    return true;
}

bool ff_vive_vp9_deliver_picture(uint64_t job, uint64_t existing, uint64_t index, uint64_t *rc)
{
    VP9PictureSession *f = vp9_picture(job);
    const AVFrame *src = existing ? f->s->s.refs[index].f : f->s->s.frames[CUR_FRAME].tf.f;
    const int ret = av_frame_ref(f->output, src);
    if (ret >= 0) {
        if (existing) {
            f->output->pts = f->packet->pts;
            f->output->pkt_dts = f->packet->dts;
        }
        *f->got_frame = 1;
    }
    *rc = (int64_t)ret;
    return true;
}

bool ff_vive_vp9_save_history(uint64_t job, uint64_t segment, uint64_t previous)
{
    VP9Context *s = vp9_picture(job)->s;
    vp9_frame_replace(&s->s.frames[segment ? REF_FRAME_SEGMAP : REF_FRAME_MVPAIR],
                      &s->s.frames[previous ? CUR_FRAME : BLANK_FRAME]);
    return true;
}

bool ff_vive_vp9_alloc_current(uint64_t job, uint64_t *rc)
{
    VP9PictureSession *f = vp9_picture(job);
    VP9Frame *current = &f->s->s.frames[CUR_FRAME];
    vp9_frame_unref(current);
    *rc = (int64_t)vp9_frame_alloc(f->avctx, current);
    return true;
}

bool ff_vive_vp9_attach_picture(uint64_t job, uint64_t key, uint64_t lossless, uint64_t intra,
                                uint64_t *w, uint64_t *h, uint64_t *pw, uint64_t *ph)
{
    VP9Context *s = vp9_picture(job)->s;
    VP9Frame *current = &s->s.frames[CUR_FRAME];
    AVFrame *f = current->tf.f;
    const AVFrame *previous = s->s.frames[REF_FRAME_MVPAIR].tf.f;
    current->header_ref = av_refstruct_ref(s->header_ref);
    current->frame_header = s->frame_header;
    f->flags = (f->flags & ~(AV_FRAME_FLAG_KEY | AV_FRAME_FLAG_LOSSLESS)) |
               (key ? AV_FRAME_FLAG_KEY : 0) | (lossless ? AV_FRAME_FLAG_LOSSLESS : 0);
    f->pict_type = intra ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_P;
    *w = f->width;
    *h = f->height;
    *pw = previous ? previous->width : 0;
    *ph = previous ? previous->height : 0;
    return true;
}

bool ff_vive_vp9_drop_segments(uint64_t job)
{
    vp9_frame_unref(&vp9_picture(job)->s->s.frames[REF_FRAME_SEGMAP]);
    return true;
}

bool ff_vive_vp9_hw_step(uint64_t job, uint64_t phase, uint64_t *rc)
{
    VP9PictureSession *f = vp9_picture(job);
    const FFHWAccel *hw = ffhwaccel(f->avctx->hwaccel);
    if (phase == 0) *rc = (int64_t)hw->start_frame(f->avctx, f->packet->buf, f->packet->data, f->packet->size);
    else if (phase == 1) *rc = (int64_t)hw->decode_slice(f->avctx, f->packet->data, f->packet->size);
    else *rc = (int64_t)hw->end_frame(f->avctx);
    return true;
}

bool ff_vive_vp9_alloc_tiles(uint64_t job, uint64_t two_pass, uint64_t *rc)
{
    VP9PictureSession *f = vp9_picture(job);
    VP9Context *s = f->s;
    const unsigned luma = 16 * s->sb_cols, uv = luma >> s->ss_h;
    if (!vive_vp9_tile_contexts(s->above_partition_ctx, s->cols, s->above_skip_ctx, s->cols,
                                s->above_mode_ctx, 2 * s->cols, s->above_y_nnz_ctx, luma,
                                s->above_uv_nnz_ctx[0], uv, s->above_uv_nnz_ctx[1], uv,
                                s->above_segpred_ctx, s->cols, s->s.h.keyframe || s->s.h.intraonly))
        return false;
    s->pass = s->s.frames[CUR_FRAME].uses_2pass = two_pass;
    *rc = (int64_t)update_block_buffers(f->avctx);
    return true;
}

bool ff_vive_vp9_store_parallel_prob(uint64_t job)
{
    VP9Context *s = vp9_picture(job)->s;
    const int id = s->s.h.framectxid;
    if (!vive_vp9_parallel_probabilities((const uint8_t *)s->prob.coef, sizeof(s->prob.coef),
                                         (uint8_t *)s->prob_ctx[id].coef, sizeof(s->prob_ctx[id].coef), s->s.h.txfmmode))
        return false;
    s->prob_ctx[id].p = s->prob.p;
    return true;
}

bool ff_vive_vp9_init_tile_sync(uint64_t job, uint64_t row)
{
#if HAVE_THREADS
    atomic_init(&vp9_picture(job)->s->entries[row], 0);
#endif
    return true;
}

bool ff_vive_vp9_restore_tile(uint64_t job, uint64_t index)
{
    VP9TileData *td = &vp9_picture(job)->s->td[index];
    td->b = td->b_base;
    td->block = td->block_base;
    td->uvblock[0] = td->uvblock_base[0];
    td->uvblock[1] = td->uvblock_base[1];
    td->eob = td->eob_base;
    td->uveob[0] = td->uveob_base[0];
    td->uveob[1] = td->uveob_base[1];
    td->error_info = 0;
    return true;
}

bool ff_vive_vp9_run_tiles(uint64_t job, uint64_t offset, uint64_t sliced, uint64_t *rc)
{
    VP9PictureSession *f = vp9_picture(job);
    const uint8_t *data = f->packet->data + offset;
    const int size = f->packet->size - offset;
#if HAVE_THREADS
    if (sliced) {
        const int ret = vp9_slice_packets(f->avctx, data, size);
        if (ret >= 0)
            ff_slice_thread_execute_with_mainfunc(f->avctx, decode_tiles_mt, loopfilter_proc,
                                                 f->s->td, NULL, f->s->s.h.tiling.tile_cols);
        *rc = (int64_t)ret;
        return true;
    }
#endif
    *rc = (int64_t)decode_tiles(f->avctx, data, size);
    return true;
}

bool ff_vive_vp9_add_counts(uint64_t job, uint64_t i)
{
    VP9Context *s = vp9_picture(job)->s;
    return vive_vp9_accumulate_tile((const uint8_t *)&s->td[i].counts, sizeof(s->td[i].counts),
                                    (uint8_t *)&s->td[0].counts, sizeof(s->td[0].counts), HAVE_BIGENDIAN);
}

bool ff_vive_vp9_adapt_picture(uint64_t job)
{
    ff_vp9_adapt_probs(vp9_picture(job)->s);
    return true;
}

bool ff_vive_vp9_set_pass(uint64_t job, uint64_t pass)
{
    vp9_picture(job)->s->pass = pass;
    return true;
}

bool ff_vive_vp9_tile_error(uint64_t job, uint64_t *error)
{
    *error = (int64_t)vp9_picture(job)->s->td->error_info;
    return true;
}

bool ff_vive_vp9_export_picture(uint64_t job, uint64_t *rc)
{
    VP9Context *s = vp9_picture(job)->s;
    *rc = (int64_t)vp9_export_enc_params(s, &s->s.frames[CUR_FRAME]);
    return true;
}

bool ff_vive_vp9_complete_picture(uint64_t job)
{
    ff_progress_frame_report(&vp9_picture(job)->s->s.frames[CUR_FRAME].tf, INT_MAX);
    return true;
}

static int vp9_decode_frame(AVCodecContext *avctx, AVFrame *frame, int *got_frame, AVPacket *pkt)
{
    VP9Context *s = avctx->priv_data;
    VP9PictureSession job = { avctx, s, pkt, frame, got_frame };
    uint64_t result;
    av_assert0(vive_vp9_decode_picture((uintptr_t)&job, pkt->size, !!s->s.frames[REF_FRAME_SEGMAP].segmentation_map,
               s->s.h.segmentation.enabled, s->s.h.segmentation.update_map, HAVE_THREADS ? avctx->active_thread_type : 0,
               !!(avctx->export_side_data & AV_CODEC_EXPORT_DATA_VIDEO_ENC_PARAMS), (int64_t)AVERROR_INVALIDDATA, &result));
    return (int)result;
}
