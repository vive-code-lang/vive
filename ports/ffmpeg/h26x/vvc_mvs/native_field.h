/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_mvs.h"
#include "vvc_mv_field.h"

static inline size_t vvc_mv_grid_bytes(const VVCPPS *p)
{
    return (size_t)p->min_pu_width * p->min_pu_height * sizeof(MvField);
}
static inline size_t vvc_mv_block_bytes(const VVCPPS *p)
{
    return (size_t)p->min_cb_width * p->min_cb_height;
}
static int compare_mv_ref_idx(const MvField *n, const MvField *o)
{
    uint64_t same;
    av_assert0(vive_vvc_mv_same((const uint8_t *)n, sizeof(*n), 0, (const uint8_t *)o, o ? sizeof(*o) : 0, 0, 0, &same));
    return same;
}
