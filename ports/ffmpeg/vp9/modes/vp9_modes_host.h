/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_modes.h"
#include "vive_vpx_cursor.h"

static void vp9_read_common_mode(VP9TileData *td)
{
    const VP9Context *s = td->s;
    VP9Block *b = td->b;
    const int row = td->row, col = td->col, row7 = td->row7, stride = 8 * s->sb_cols;
    const int width = ff_vp9_bwh_tab[1][b->bs][0], height = ff_vp9_bwh_tab[1][b->bs][1];
    const int w = FFMIN(width, s->cols - col), h = FFMIN(height, s->rows - row);
    const int intra = s->s.h.keyframe || s->s.h.intraonly;
    const VP9Frame *prev = &s->s.frames[REF_FRAME_SEGMAP];
    uint8_t *above = &s->above_segpred_ctx[col], *left = &td->left_segpred_ctx[row7];
    uint8_t cursor[32];
    const size_t available = vive_vpx_load_cursor(cursor, td->c);
    uint64_t segment, previous, store, mark, skip, pred, transform;
    av_assert0(vive_vp9_segment(td->c->buffer, available,
               (const uint8_t *)ff_vp9_segmentation_tree, sizeof(ff_vp9_segmentation_tree),
               s->s.h.segmentation.prob, sizeof(s->s.h.segmentation.prob),
               s->s.h.segmentation.pred_prob, sizeof(s->s.h.segmentation.pred_prob), cursor, sizeof(cursor),
               s->s.h.segmentation.enabled, intra, s->s.h.segmentation.update_map, s->s.h.segmentation.temporal,
               !s->s.h.errorres && prev->segmentation_map, above[0] + left[0], &segment, &previous, &store, &mark));
    if (previous) {
        if (!prev->uses_2pass)
            ff_progress_frame_await(&prev->tf, row >> 3);
        av_assert0(vive_vp9_segment_minimum(prev->segmentation_map + row * stride + col,
                   (h - 1) * stride + w, stride, w, h, &segment));
    }
    b->seg_id = segment;
    uint8_t *map = store ? s->s.frames[CUR_FRAME].segmentation_map + row * stride + col : NULL;
    av_assert0(vive_vp9_store_segment(map, store ? (height - 1) * stride + width : 0,
               above, w, left, h, stride, width, height, segment, mark, store));

    const uint8_t above_flags[] = { s->above_skip_ctx[col], s->above_intra_ctx[col], s->above_txfm_ctx[col] };
    const uint8_t left_flags[] = { td->left_skip_ctx[row7], td->left_intra_ctx[row7], td->left_txfm_ctx[row7] };
    av_assert0(vive_vp9_block_flags(td->c->buffer, available,
               s->prob.p.skip, sizeof(s->prob.p.skip), s->prob.p.intra, sizeof(s->prob.p.intra),
               (const uint8_t *)s->prob.p.tx32p, offsetof(ProbContext, skip) - offsetof(ProbContext, tx32p),
               above_flags, sizeof(above_flags), left_flags, sizeof(left_flags), cursor, sizeof(cursor),
               (uint8_t *)td->counts.skip, sizeof(td->counts.skip), (uint8_t *)td->counts.intra, sizeof(td->counts.intra),
               (uint8_t *)td->counts.tx32p, offsetof(VP9TileData, counts.skip) - offsetof(VP9TileData, counts.tx32p),
               HAVE_BIGENDIAN, row > 0, col > td->tile_col_start, intra, s->s.h.segmentation.enabled,
               s->s.h.segmentation.feat[segment].skip_enabled, s->s.h.segmentation.feat[segment].ref_enabled,
               s->s.h.segmentation.feat[segment].ref_val, b->bs, s->s.h.txfmmode, &skip, &pred, &transform));
    vive_vpx_store_cursor(td->c, cursor);
    b->skip = skip;
    b->intra = pred;
    b->tx = transform;
}

static void vp9_read_intra_modes(VP9TileData *td)
{
    const VP9Context *s = td->s;
    VP9Block *b = td->b;
    const int aw = ff_vp9_bwh_tab[0][b->bs][0], lh = ff_vp9_bwh_tab[0][b->bs][1];
    uint8_t state[32];
    uint64_t chroma;
    const size_t available = vive_vpx_load_cursor(state, td->c);
    b->comp = 0;
    av_assert0(vive_vp9_intra_modes(td->c->buffer, available,
               (const uint8_t *)ff_vp9_intramode_tree, sizeof(ff_vp9_intramode_tree),
               (const uint8_t *)ff_vp9_default_kf_ymode_probs, sizeof(ff_vp9_default_kf_ymode_probs),
               (const uint8_t *)ff_vp9_default_kf_uvmode_probs, sizeof(ff_vp9_default_kf_uvmode_probs),
               (const uint8_t *)s->prob.p.y_mode, sizeof(s->prob.p.y_mode),
               (const uint8_t *)s->prob.p.uv_mode, sizeof(s->prob.p.uv_mode), state, sizeof(state),
               b->mode, sizeof(b->mode), s->above_mode_ctx + td->col * 2, FFMAX(2, aw),
               td->left_mode_ctx + td->row7 * 2, FFMAX(2, lh),
               (uint8_t *)td->counts.y_mode, sizeof(td->counts.y_mode), (uint8_t *)td->counts.uv_mode, sizeof(td->counts.uv_mode),
               s->s.h.keyframe || s->s.h.intraonly, b->bs, aw, lh, HAVE_BIGENDIAN, &chroma));
    b->uvmode = chroma;
    vive_vpx_store_cursor(td->c, state);
}

static unsigned vp9_reference_neighbor(int present, uint8_t intra, uint8_t compound, uint8_t ref)
{
    return present | (intra << 1) | (compound << 2) | (ref << 3);
}

static void vp9_read_block_refs(VP9TileData *td)
{
    const VP9Context *s = td->s;
    VP9Block *b = td->b;
    const int col = td->col, row7 = td->row7;
    const unsigned above = vp9_reference_neighbor(td->row > 0, s->above_intra_ctx[col], s->above_comp_ctx[col], s->above_ref_ctx[col]);
    const unsigned left = vp9_reference_neighbor(col > td->tile_col_start, td->left_intra_ctx[row7], td->left_comp_ctx[row7], td->left_ref_ctx[row7]);
    uint8_t state[32];
    uint64_t compound;
    const size_t available = vive_vpx_load_cursor(state, td->c);
    av_assert0(vive_vp9_block_refs(td->c->buffer, available, s->prob.p.comp, sizeof(s->prob.p.comp),
               s->prob.p.comp_ref, sizeof(s->prob.p.comp_ref), (const uint8_t *)s->prob.p.single_ref, sizeof(s->prob.p.single_ref),
               s->s.h.signbias, sizeof(s->s.h.signbias), state, sizeof(state), b->ref, sizeof(b->ref),
               (uint8_t *)td->counts.comp, sizeof(td->counts.comp), (uint8_t *)td->counts.comp_ref, sizeof(td->counts.comp_ref),
               (uint8_t *)td->counts.single_ref, sizeof(td->counts.single_ref), HAVE_BIGENDIAN, above, left, s->s.h.comppredmode,
               s->s.h.segmentation.enabled && s->s.h.segmentation.feat[b->seg_id].ref_enabled,
               s->s.h.segmentation.feat[b->seg_id].ref_val, s->s.h.fixcompref,
               s->s.h.varcompref[0], s->s.h.varcompref[1], &compound));
    b->comp = compound;
    vive_vpx_store_cursor(td->c, state);
}

typedef struct VP9ModeMotion {
    VP9TileData *td;
    const uint8_t *base;
} VP9ModeMotion;

bool ff_vive_vp9_block_motion(uint64_t handle, uint64_t i, uint64_t sub, uint64_t mode,
                              uint8_t *state, size_t state_size, uint8_t *vectors, size_t vector_size)
{
    const VP9ModeMotion *job = (const VP9ModeMotion *)(uintptr_t)handle;
    VPXRangeCoder *c = job->td->c;
    c->buffer = job->base;
    vive_vpx_store_cursor(c, state);
    ff_vp9_fill_mv(job->td, (VP9mv *)(vectors + i * sizeof(job->td->b->mv[0])), mode, (int32_t)(uint32_t)sub);
    vive_vpx_load_cursor(state, c);
    AV_WL64(state, c->buffer - job->base);
    return true;
}

static unsigned vp9_read_inter_modes(VP9TileData *td)
{
    const VP9Context *s = td->s;
    VP9Block *b = td->b;
    const int col = td->col, row7 = td->row7;
    uint8_t state[32];
    uint64_t filter;
    VP9ModeMotion motion = { td, td->c->buffer };
    const size_t available = vive_vpx_load_cursor(state, td->c);
    av_assert0(vive_vp9_inter_modes(motion.base, available,
               (const uint8_t *)ff_vp9_inter_mode_tree, sizeof(ff_vp9_inter_mode_tree),
               (const uint8_t *)ff_vp9_filter_tree, sizeof(ff_vp9_filter_tree),
               (const uint8_t *)s->prob.p.mv_mode, sizeof(s->prob.p.mv_mode), (const uint8_t *)s->prob.p.filter, sizeof(s->prob.p.filter),
               s->above_mode_ctx + col, ff_vp9_bwh_tab[1][b->bs][0], td->left_mode_ctx + row7, ff_vp9_bwh_tab[1][b->bs][1],
               state, sizeof(state), b->mode, sizeof(b->mode), (uint8_t *)b->mv, sizeof(b->mv),
               (uint8_t *)td->counts.mv_mode, sizeof(td->counts.mv_mode), (uint8_t *)td->counts.filter, sizeof(td->counts.filter),
               (uintptr_t)&motion, b->bs, s->s.h.segmentation.enabled && s->s.h.segmentation.feat[b->seg_id].skip_enabled,
               s->s.h.filtermode, td->row > 0, col > td->tile_col_start, s->above_filter_ctx[col], td->left_filter_ctx[row7],
               HAVE_BIGENDIAN, &filter));
    td->c->buffer = motion.base;
    vive_vpx_store_cursor(td->c, state);
    b->filter = s->s.h.filtermode == FILTER_SWITCHABLE ? ff_vp9_filter_lut[filter] : s->s.h.filtermode;
    return filter;
}

static void decode_mode(VP9TileData *td)
{
    const VP9Context *s = td->s;
    VP9Block *b = td->b;
    const int col = td->col, row7 = td->row7, stride = 8 * s->sb_cols;
    const int width = ff_vp9_bwh_tab[1][b->bs][0], height = ff_vp9_bwh_tab[1][b->bs][1];
    const int w = FFMIN(s->cols - col, width), h = FFMIN(s->rows - td->row, height);
    const int frame_intra = s->s.h.keyframe || s->s.h.intraonly;
    unsigned ref = 0, filter = 0;
    vp9_read_common_mode(td);
    if (b->intra) {
        vp9_read_intra_modes(td);
    } else {
        vp9_read_block_refs(td);
        filter = vp9_read_inter_modes(td);
        ref = b->ref[b->comp ? s->s.h.signbias[s->s.h.varcompref[0]] : 0];
    }
#define MODE_EDGE(ctx, dir, at, n, dim) \
    av_assert0(vive_vp9_mode_edge((ctx)->dir##_skip_ctx + at, n, (ctx)->dir##_txfm_ctx + at, n, \
               (ctx)->dir##_partition_ctx + at, n, (ctx)->dir##_intra_ctx + at, n, (ctx)->dir##_comp_ctx + at, n, \
               (ctx)->dir##_mode_ctx + at, n, (ctx)->dir##_ref_ctx + at, n, (ctx)->dir##_filter_ctx + at, n, \
               dim, frame_intra, b->skip, b->tx, b->intra, b->comp, b->mode[3], ref, \
               s->s.h.filtermode == FILTER_SWITCHABLE, filter))
    MODE_EDGE(s, above, col, width, ff_vp9_bwh_tab[0][b->bs][0]);
    MODE_EDGE(td, left, row7, height, ff_vp9_bwh_tab[0][b->bs][1]);
#undef MODE_EDGE
    if (!frame_intra) {
        av_assert0(vive_vp9_motion_edge((const uint8_t *)b->mv, sizeof(b->mv), (uint8_t *)&s->above_mv_ctx[2 * col],
                   2 * w * sizeof(s->above_mv_ctx[0]), b->bs, 2));
        av_assert0(vive_vp9_motion_edge((const uint8_t *)b->mv, sizeof(b->mv), (uint8_t *)&td->left_mv_ctx[2 * row7],
                   2 * h * sizeof(td->left_mv_ctx[0]), b->bs, 1));
    }
    VP9mvrefPair *map = s->s.frames[CUR_FRAME].mv + td->row * stride + col;
    av_assert0(vive_vp9_store_mvmap((const uint8_t *)b->mv, sizeof(b->mv), b->ref, sizeof(b->ref),
               (uint8_t *)map, ((h - 1) * stride + w) * sizeof(*map), w, h, stride, sizeof(*map),
               offsetof(VP9mvrefPair, mv), offsetof(VP9mvrefPair, ref), b->intra, b->comp));
}
