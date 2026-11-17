/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_execution.h"

typedef struct VP9TileSession {
    AVCodecContext *avctx;
    const uint8_t *packet;
} VP9TileSession;

static VP9Context *vp9_session_context(uint64_t job)
{
    return ((const VP9TileSession *)(uintptr_t)job)->avctx->priv_data;
}

bool ff_vive_vp9_grid_limits(uint64_t job, uint64_t vertical, uint64_t index, uint64_t *first, uint64_t *last)
{
    const VP9Context *s = vp9_session_context(job);
    int start, end;
    set_tile_offset(&start, &end, index, vertical ? s->s.h.tiling.log2_tile_rows : s->s.h.tiling.log2_tile_cols,
                    vertical ? s->sb_rows : s->sb_cols);
    *first = start;
    *last = end;
    return true;
}

bool ff_vive_vp9_open_range(uint64_t job, uint64_t worker, uint64_t coder, uint64_t offset, uint64_t size,
                            uint64_t *status)
{
    const VP9TileSession *session = (const VP9TileSession *)(uintptr_t)job;
    VPXRangeCoder *c = &vp9_session_context(job)->td[worker].c_b[coder];
    int ret = ff_vpx_init_range_decoder(c, session->packet + offset, size);
    if (ret >= 0 && vpx_rac_get_prob_branchy(c, 128))
        ret = AVERROR_INVALIDDATA;
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_vp9_start_column(uint64_t job, uint64_t worker, uint64_t first)
{
    vp9_session_context(job)->td[worker].tile_col_start = first;
    return true;
}

bool ff_vive_vp9_select_range(uint64_t job, uint64_t worker, uint64_t coder)
{
    VP9TileData *td = &vp9_session_context(job)->td[worker];
    td->c = &td->c_b[coder];
    return true;
}

bool ff_vive_vp9_reset_left(uint64_t job, uint64_t worker)
{
    const VP9Context *s = vp9_session_context(job);
    VP9TileData *td = &s->td[worker];
    return vive_vp9_tile_contexts(td->left_partition_ctx, sizeof(td->left_partition_ctx),
                                  td->left_skip_ctx, sizeof(td->left_skip_ctx), td->left_mode_ctx, sizeof(td->left_mode_ctx),
                                  td->left_y_nnz_ctx, sizeof(td->left_y_nnz_ctx),
                                  td->left_uv_nnz_ctx[0], sizeof(td->left_uv_nnz_ctx[0]),
                                  td->left_uv_nnz_ctx[1], sizeof(td->left_uv_nnz_ctx[1]),
                                  td->left_segpred_ctx, sizeof(td->left_segpred_ctx), s->s.h.keyframe || s->s.h.intraonly);
}

bool ff_vive_vp9_run_superblock(uint64_t job, uint64_t worker, uint64_t row, uint64_t col, uint64_t index,
                                uint64_t yoff, uint64_t uvoff, uint64_t clear, uint64_t replay,
                                uint64_t check, uint64_t *status)
{
    const VP9Context *s = vp9_session_context(job);
    VP9TileData *td = &s->td[worker];
    VP9Filter *filter = &s->lflvl[index];
    if (clear && !vive_vp9_clear_filter_mask((uint8_t *)filter->mask, sizeof(filter->mask)))
        return false;
    if (check && vpx_rac_is_end(td->c)) {
        *status = (int64_t)AVERROR_INVALIDDATA;
    } else {
        if (replay)
            decode_sb_mem(td, row, col, filter, (ptrdiff_t)yoff, (ptrdiff_t)uvoff, BL_64X64);
        else
            decode_sb(td, row, col, filter, (ptrdiff_t)yoff, (ptrdiff_t)uvoff, BL_64X64);
        *status = 0;
    }
    return true;
}

bool ff_vive_vp9_keep_border(uint64_t job, uint64_t plane, uint64_t dst, uint64_t src, uint64_t bytes)
{
    const VP9Context *s = vp9_session_context(job);
    const AVFrame *f = s->s.frames[CUR_FRAME].tf.f;
    return vive_vp9_prediction_border(f->data[plane] + (ptrdiff_t)src, bytes, s->intra_pred_data[plane] + dst, bytes);
}

bool ff_vive_vp9_deblock_superblock(uint64_t job, uint64_t row, uint64_t col, uint64_t index,
                                   uint64_t yoff, uint64_t uvoff)
{
    const VP9TileSession *session = (const VP9TileSession *)(uintptr_t)job;
    ff_vp9_loopfilter_sb(session->avctx, vp9_session_context(job)->lflvl + index, row, col,
                         (ptrdiff_t)yoff, (ptrdiff_t)uvoff);
    return true;
}

bool ff_vive_vp9_complete_row(uint64_t job, uint64_t tile, uint64_t row)
{
    VP9Context *s = vp9_session_context(job);
#if HAVE_THREADS
    if (tile) {
        vp9_report_tile_progress(s, row, 1);
        return true;
    }
#endif
    ff_progress_frame_report(&s->s.frames[CUR_FRAME].tf, row);
    return true;
}

bool ff_vive_vp9_wait_row(uint64_t job, uint64_t row, uint64_t workers)
{
#if HAVE_THREADS
    vp9_await_tile_progress(vp9_session_context(job), row, workers);
#endif
    return true;
}

static int decode_tiles(AVCodecContext *avctx, const uint8_t *data, int size)
{
    VP9TileSession job = { avctx, data };
    const VP9Context *s = avctx->priv_data;
    const AVFrame *f = s->s.frames[CUR_FRAME].tf.f;
    uint64_t status;
    av_assert0(vive_vp9_serial_tiles(data, size, (uintptr_t)&job, s->s.h.tiling.tile_rows, s->s.h.tiling.tile_cols,
               s->rows, s->cols, s->pass, s->s.h.filter.level, s->bytesperpixel, s->ss_h, s->ss_v,
               (int64_t)f->linesize[0], (int64_t)f->linesize[1], (int64_t)AVERROR_INVALIDDATA, &status));
    return (int)status;
}

#if HAVE_THREADS
static int vp9_slice_packets(AVCodecContext *avctx, const uint8_t *data, int size)
{
    VP9TileSession job = { avctx, data };
    const VP9Context *s = avctx->priv_data;
    uint64_t status;
    av_assert0(vive_vp9_tile_packets(data, size, (uintptr_t)&job, s->s.h.tiling.tile_rows,
                                    s->s.h.tiling.tile_cols, (int64_t)AVERROR_INVALIDDATA, &status));
    return (int)status;
}

static int decode_tiles_mt(AVCodecContext *avctx, void *tdata, int jobnr, int threadnr)
{
    VP9TileSession job = { avctx, NULL };
    const VP9Context *s = avctx->priv_data;
    const AVFrame *f = s->s.frames[CUR_FRAME].tf.f;
    uint64_t status;
    av_assert0(vive_vp9_slice_column((uintptr_t)&job, jobnr, s->s.h.tiling.tile_rows, s->rows, s->sb_cols,
               s->bytesperpixel, s->ss_h, s->ss_v, (int64_t)f->linesize[0], (int64_t)f->linesize[1], &status));
    return (int)status;
}

static int loopfilter_proc(AVCodecContext *avctx)
{
    VP9TileSession job = { avctx, NULL };
    const VP9Context *s = avctx->priv_data;
    const AVFrame *f = s->s.frames[CUR_FRAME].tf.f;
    av_assert0(vive_vp9_filter_worker((uintptr_t)&job, s->sb_rows, s->sb_cols, s->cols, s->s.h.tiling.tile_cols,
               s->s.h.filter.level, s->bytesperpixel, s->ss_h, s->ss_v, (int64_t)f->linesize[0], (int64_t)f->linesize[1]));
    return 0;
}
#endif
