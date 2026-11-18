/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_walk.h"
typedef struct ViveVP9Walk {
    VP9TileData *tile;
    VP9Filter *filter;
} ViveVP9Walk;

bool ff_vive_vp9_partition_neighbors(uint64_t handle, uint64_t row, uint64_t col, uint64_t *above, uint64_t *left)
{
    const VP9TileData *td = ((const ViveVP9Walk *)(uintptr_t)handle)->tile;
    *above = td->s->above_partition_ctx[col];
    *left = td->left_partition_ctx[row & 7];
    return true;
}

bool ff_vive_vp9_partition_decide(uint64_t handle, uint64_t probability, uint64_t *bit)
{
    const ViveVP9Walk *job = (const ViveVP9Walk *)(uintptr_t)handle;
    *bit = vpx_rac_get_prob(job->tile->c, probability);
    return true;
}

bool ff_vive_vp9_partition_recorded(uint64_t handle, uint64_t *level, uint64_t *shape)
{
    const VP9Block *b = ((const ViveVP9Walk *)(uintptr_t)handle)->tile->b;
    *level = b->bl;
    *shape = b->bp;
    return true;
}

bool ff_vive_vp9_partition_block(uint64_t handle, uint64_t row, uint64_t col, uint64_t yoff, uint64_t uvoff,
                                 uint64_t level, uint64_t shape)
{
    const ViveVP9Walk *job = (const ViveVP9Walk *)(uintptr_t)handle;
    ff_vp9_decode_block(job->tile, row, col, job->filter, yoff, uvoff, level, shape);
    return true;
}

static void vp9_walk_blocks(VP9TileData *td, int row, int col, VP9Filter *filter,
                            ptrdiff_t yoff, ptrdiff_t uvoff, enum BlockLevel level, int replay)
{
    const VP9Context *s = td->s;
    const AVFrame *f = s->s.frames[CUR_FRAME].tf.f;
    const uint8_t *p = s->s.h.keyframe || s->s.h.intraonly ? (const uint8_t *)ff_vp9_default_kf_partition_probs
                                                           : (const uint8_t *)s->prob.p.partition;
    uint16_t stack[1 + 4 * BL_8X8];
    ViveVP9Walk job = { td, filter };
    av_assert0(vive_vp9_superblock((uintptr_t)&job, p, sizeof(s->prob.p.partition),
               (uint8_t *)td->counts.partition, sizeof(td->counts.partition), (uint8_t *)stack, sizeof(stack),
               HAVE_BIGENDIAN, replay, s->rows, s->cols, row, col, yoff, uvoff, f->linesize[0], f->linesize[1],
               s->bytesperpixel, s->ss_h, s->ss_v, level));
}

static void decode_sb(VP9TileData *td, int row, int col, VP9Filter *filter,
                      ptrdiff_t yoff, ptrdiff_t uvoff, enum BlockLevel level)
{
    vp9_walk_blocks(td, row, col, filter, yoff, uvoff, level, 0);
}

static void decode_sb_mem(VP9TileData *td, int row, int col, VP9Filter *filter,
                          ptrdiff_t yoff, ptrdiff_t uvoff, enum BlockLevel level)
{
    vp9_walk_blocks(td, row, col, filter, yoff, uvoff, level, 1);
}

static void set_tile_offset(int *start, int *end, int index, int log_tiles, int superblocks)
{
    uint64_t first, last;
    av_assert0(vive_vp9_tile_bounds(index, log_tiles, superblocks, &first, &last));
    *start = first;
    *end = last;
}
