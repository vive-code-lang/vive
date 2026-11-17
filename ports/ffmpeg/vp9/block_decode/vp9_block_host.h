/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_block.h"

typedef struct VP9BlockJob {
    VP9TileData *td;
    VP9Filter *filter;
    ptrdiff_t yoff, uvoff;
} VP9BlockJob;

static inline VP9BlockJob *vp9_block_job(uint64_t job)
{
    return (VP9BlockJob *)(uintptr_t)job;
}

bool ff_vive_vp9_begin_block(uint64_t job, uint64_t row, uint64_t col, uint64_t xmin,
                             uint64_t ymin, uint64_t xmax, uint64_t ymax)
{
    VP9TileData *td = vp9_block_job(job)->td;
    td->row = row;
    td->col = col;
    td->row7 = row & 7;
    td->col7 = col & 7;
    td->min_mv.x = (int32_t)xmin;
    td->min_mv.y = (int32_t)ymin;
    td->max_mv.x = (int32_t)xmax;
    td->max_mv.y = (int32_t)ymax;
    return true;
}

bool ff_vive_vp9_block_entropy(uint64_t job, uint64_t shape, uint64_t level, uint64_t partition)
{
    VP9TileData *td = vp9_block_job(job)->td;
    td->b->bs = shape;
    td->b->bl = level;
    td->b->bp = partition;
    decode_mode(td);
    return true;
}

bool ff_vive_vp9_block_fields(uint64_t job, uint64_t replay, uint64_t *tx, uint64_t *uvtx, uint64_t *skipped,
                              uint64_t *intra, uint64_t *segment, uint64_t *ref, uint64_t *mode)
{
    const VP9Block *b = vp9_block_job(job)->td->b;
    *tx = b->tx;
    *uvtx = replay ? b->uvtx : 0;
    *skipped = b->skip;
    *intra = b->intra;
    *segment = b->seg_id;
    *ref = b->intra ? 0 : b->ref[0];
    *mode = b->mode[3];
    return true;
}

bool ff_vive_vp9_describe_block(uint64_t job, uint64_t uvtx, uint64_t log_width, uint64_t log_height)
{
    VP9TileData *td = vp9_block_job(job)->td;
    td->b->uvtx = uvtx;
    if (td->block_structure) {
        const unsigned i = td->nb_block_structure++;
        td->block_structure[i].row = td->row;
        td->block_structure[i].col = td->col;
        td->block_structure[i].block_size_idx_x = log_width;
        td->block_structure[i].block_size_idx_y = log_height;
    }
    return true;
}

bool ff_vive_vp9_block_coefficients(uint64_t job, uint64_t deep, uint64_t *present)
{
    VP9TileData *td = vp9_block_job(job)->td;
    *present = deep ? decode_coeffs_16bpp(td) : decode_coeffs_8bpp(td);
    return true;
}

bool ff_vive_vp9_block_skipped(uint64_t job, uint64_t no_coefficients, uint64_t width,
                               uint64_t height, uint64_t sx, uint64_t sy)
{
    VP9TileData *td = vp9_block_job(job)->td;
    const VP9Context *s = td->s;
    const int col = td->col, row = td->row7;
    if (no_coefficients) {
        td->b->skip = 1;
        return vive_vp9_mark_skipped(s->above_skip_ctx + col, width, td->left_skip_ctx + row, height);
    }
    const unsigned x = (col * 2) >> sx, y = (row * 2) >> sy;
    const unsigned w = (2 * width) >> sx, h = (2 * height) >> sy;
    return vive_vp9_clear_nnz(s->above_y_nnz_ctx + 2 * col, 2 * width,
                              s->above_uv_nnz_ctx[0] + x, w, s->above_uv_nnz_ctx[1] + x, w) &&
           vive_vp9_clear_nnz(td->left_y_nnz_ctx + 2 * row, 2 * height,
                              td->left_uv_nnz_ctx[0] + y, h, td->left_uv_nnz_ctx[1] + y, h);
}

bool ff_vive_vp9_block_advance(uint64_t job, uint64_t coefficients, uint64_t uv_coefficients,
                               uint64_t ends, uint64_t uv_ends)
{
    VP9TileData *first = vp9_block_job(job)->td->s->td;
    first->b++;
    first->block += coefficients;
    first->uvblock[0] += uv_coefficients;
    first->uvblock[1] += uv_coefficients;
    first->eob += ends;
    first->uveob[0] += uv_ends;
    first->uveob[1] += uv_ends;
    return true;
}

bool ff_vive_vp9_block_destination(uint64_t job, uint64_t chroma, uint64_t scratch)
{
    VP9BlockJob *f = vp9_block_job(job);
    VP9TileData *td = f->td;
    const AVFrame *frame = td->s->s.frames[CUR_FRAME].tf.f;
    if (chroma) {
        td->dst[1] = scratch ? td->tmp_uv[0] : frame->data[1] + f->uvoff;
        td->dst[2] = scratch ? td->tmp_uv[1] : frame->data[2] + f->uvoff;
        td->uv_stride = scratch ? 128 : frame->linesize[1];
    } else {
        td->dst[0] = scratch ? td->tmp_y : frame->data[0] + f->yoff;
        td->y_stride = scratch ? 128 : frame->linesize[0];
    }
    return true;
}

bool ff_vive_vp9_reconstruct_block(uint64_t job, uint64_t intra, uint64_t deep)
{
    VP9BlockJob *f = vp9_block_job(job);
    if (intra) {
        if (deep) ff_vp9_intra_recon_16bpp(f->td, f->yoff, f->uvoff);
        else ff_vp9_intra_recon_8bpp(f->td, f->yoff, f->uvoff);
    } else {
        if (deep) ff_vp9_inter_recon_16bpp(f->td);
        else ff_vp9_inter_recon_8bpp(f->td);
    }
    return true;
}

bool ff_vive_vp9_copy_visible(uint64_t job, uint64_t plane, uint64_t width, uint64_t rows)
{
    VP9BlockJob *f = vp9_block_job(job);
    const VP9TileData *td = f->td;
    const AVFrame *frame = td->s->s.frames[CUR_FRAME].tf.f;
    const uint8_t *src = plane ? td->tmp_uv[plane - 1] : td->tmp_y;
    ptrdiff_t stride = frame->linesize[plane];
    ptrdiff_t last = ((ptrdiff_t)rows - 1) * stride, low = FFMIN(0, last);
    uint8_t *row0 = frame->data[plane] + (plane ? f->uvoff : f->yoff);
    return vive_vp9_copy_overhang(src, (rows - 1) * 128 + width, row0 + low,
                                  FFMAX(0, last) - low + width, -low, stride, width, rows);
}

bool ff_vive_vp9_block_filters(uint64_t job, uint64_t width, uint64_t height, uint64_t w,
                               uint64_t h, uint64_t col_end, uint64_t row_end,
                               uint64_t tx, uint64_t uvtx, uint64_t skip, uint64_t strength)
{
    VP9BlockJob *f = vp9_block_job(job);
    const VP9TileData *td = f->td;
    const int sx = td->s->ss_h, sy = td->s->ss_v;
    return vive_vp9_filter_level(f->filter->level, sizeof(f->filter->level), td->row7, td->col7, width, height, strength) &&
           vive_vp9_edge_masks((uint8_t *)f->filter->mask[0], sizeof(f->filter->mask[0]), 0, 0, td->row7, td->col7,
                               w, h, 0, 0, tx, skip) &&
           (!(sx || sy) || vive_vp9_edge_masks((uint8_t *)f->filter->mask[1], sizeof(f->filter->mask[1]),
                               sx, sy, td->row7, td->col7, w, h, col_end, row_end, uvtx, skip));
}

void ff_vp9_decode_block(VP9TileData *td, int row, int col, VP9Filter *filter, ptrdiff_t yoff,
                         ptrdiff_t uvoff, enum BlockLevel level, enum BlockPartition partition)
{
    const VP9Context *s = td->s;
    const AVFrame *f = s->s.frames[CUR_FRAME].tf.f;
    VP9BlockJob job = { td, filter, yoff, uvoff };
    av_assert0(vive_vp9_decode_leaf((const uint8_t *)ff_vp9_bwh_tab[1], sizeof(ff_vp9_bwh_tab[1]),
               (const uint8_t *)s->s.h.segmentation.feat, sizeof(s->s.h.segmentation.feat),
               (uintptr_t)&job, row, col, level, partition, s->cols, s->rows, s->pass, s->s.h.bpp,
               s->bytesperpixel, s->ss_h, s->ss_v, s->pass == 1 ? 0 : (int64_t)f->linesize[0],
               s->pass == 1 ? 0 : (int64_t)f->linesize[1], s->s.h.filter.level,
               sizeof(s->s.h.segmentation.feat[0]),
               (const uint8_t *)s->s.h.segmentation.feat[0].lflvl - (const uint8_t *)s->s.h.segmentation.feat));
}
