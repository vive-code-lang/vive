/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_motion.h"
#include "vive_vpx_cursor.h"
#include "libavutil/avassert.h"

static uint32_t vive_vp9_pack_mv(VP9mv m)
{
    return (uint16_t)m.x | ((uint32_t)(uint16_t)m.y << 16);
}

static uint64_t vp9_motion_limits(int x, int y)
{
    return (uint32_t)x | ((uint64_t)(uint32_t)y << 32);
}

bool ff_vive_vp9_mv_pair(uint64_t ctx, uint64_t previous, uint64_t row, uint64_t col,
                         uint64_t *ref0, uint64_t *ref1, uint64_t *a, uint64_t *b)
{
    const VP9TileData *td = (const VP9TileData *)(uintptr_t)ctx;
    const VP9Frame *frame = &td->s->s.frames[previous ? REF_FRAME_MVPAIR : CUR_FRAME];
    const VP9mvrefPair *p = &frame->mv[row * td->s->sb_cols * 8 + col];
    *ref0 = (uint8_t)p->ref[0];
    *ref1 = (uint8_t)p->ref[1];
    *a = vive_vp9_pack_mv(p->mv[0]);
    *b = vive_vp9_pack_mv(p->mv[1]);
    return true;
}

bool ff_vive_vp9_mv_sub(uint64_t ctx, uint64_t sub, uint64_t z, uint64_t *v)
{
    const VP9TileData *td = (const VP9TileData *)(uintptr_t)ctx;
    *v = vive_vp9_pack_mv(td->b->mv[sub][z]);
    return true;
}

bool ff_vive_vp9_mv_edge(uint64_t ctx, uint64_t left, uint64_t index, uint64_t z, uint64_t *v)
{
    const VP9TileData *td = (const VP9TileData *)(uintptr_t)ctx;
    *v = vive_vp9_pack_mv(left ? td->left_mv_ctx[index][z] : td->s->above_mv_ctx[index][z]);
    return true;
}

bool ff_vive_vp9_mv_await(uint64_t ctx, uint64_t segment)
{
    const VP9TileData *td = (const VP9TileData *)(uintptr_t)ctx;
    ff_progress_frame_await(&td->s->s.frames[REF_FRAME_MVPAIR].tf, segment);
    return true;
}

static uint64_t vp9_adjust_vector(VP9TileData *td, uint64_t predicted, uint64_t hp)
{
    const VP9Context *s = td->s;
    VPXRangeCoder *c = td->c;
    uint8_t state[32];
    const size_t bytes = vive_vpx_load_cursor(state, c);
    uint64_t vector;
    av_assert0(vive_vp9_motion_adjust(c->buffer, bytes, s->prob.p.mv_joint, sizeof(s->prob.p.mv_joint),
               (const uint8_t *)s->prob.p.mv_comp, sizeof(s->prob.p.mv_comp),
               (const uint8_t *)ff_vp9_mv_joint_tree, sizeof(ff_vp9_mv_joint_tree),
               (const uint8_t *)ff_vp9_mv_class_tree, sizeof(ff_vp9_mv_class_tree),
               (const uint8_t *)ff_vp9_mv_fp_tree, sizeof(ff_vp9_mv_fp_tree), state, sizeof(state),
               (uint8_t *)td->counts.mv_joint, sizeof(td->counts.mv_joint),
               (uint8_t *)td->counts.mv_comp, sizeof(td->counts.mv_comp),
               HAVE_BIGENDIAN, hp, predicted, &vector));
    vive_vpx_store_cursor(c, state);
    return vector;
}

void ff_vp9_fill_mv(VP9TileData *td, VP9mv *mv, int mode, int subblock)
{
    const VP9Context *s = td->s;
    for (unsigned z = 0; z < 2; ++z) {
        uint64_t write, coded, hp, value;
        av_assert0(vive_vp9_motion_predict((uintptr_t)td, td->b->ref, sizeof(td->b->ref),
                   s->s.h.signbias, sizeof(s->s.h.signbias), z, mode, td->b->comp, subblock, td->b->bs,
                   td->row, td->col, td->row7, td->tile_col_start, s->rows, s->cols,
                   s->s.h.use_last_frame_mvs, !s->s.frames[REF_FRAME_MVPAIR].uses_2pass,
                   vp9_motion_limits(td->min_mv.x, td->min_mv.y), vp9_motion_limits(td->max_mv.x, td->max_mv.y), s->s.h.highprecisionmvs,
                   &write, &coded, &hp, &value));
        if (write) {
            if (coded)
                value = vp9_adjust_vector(td, value, hp);
            mv[z].x = (int16_t)value;
            mv[z].y = (int16_t)(value >> 16);
        }
    }
}
