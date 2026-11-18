/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define MAX_SAB_SIZE ME_MAP_SIZE
#include "libavutil/intreadwrite.h"
#ifdef VIVE_MPV_SEARCH_LOCAL
#include VIVE_MPV_SEARCH_LOCAL
#else
#include "vive_mpv_search.h"
#endif

typedef struct ViveMEJob {
    MPVEncContext *s;
    const int16_t (*last)[2];
    int src, ref, size, height, flags;
    me_cmp_func luma, chroma;
} ViveMEJob;

bool ff_vive_me_distortion(uint64_t handle, uint64_t x, uint64_t y, uint64_t *score)
{
    ViveMEJob *j = (ViveMEJob *)(uintptr_t)handle;
    *score = (uint32_t)cmp(j->s, (int32_t)x, (int32_t)y, 0, 0, j->size, j->height,
                           j->ref, j->src, j->luma, j->chroma, j->flags);
    return true;
}

bool ff_vive_me_history(uint64_t handle, uint64_t at, uint64_t *x, uint64_t *y)
{
    ViveMEJob *j = (ViveMEJob *)(uintptr_t)handle;
    *x = j->last[(ptrdiff_t)at][0];
    *y = j->last[(ptrdiff_t)at][1];
    return true;
}

bool ff_vive_me_metric(uint64_t handle, uint64_t pre)
{
    ViveMEJob *j = (ViveMEJob *)(uintptr_t)handle;
    me_cmp_func *table = pre ? j->s->me.me_pre_cmp : j->s->me.me_cmp;
    j->luma = table[j->size];
    j->chroma = table[j->size + 1];
    return true;
}

static int vive_epzs(MPVEncContext *s, int *mx, int *my, int P[10][2], int src, int ref,
                     const int16_t (*last)[2], int scale, int size, int height, int small)
{
    MotionEstContext *c = &s->me;
    const int flags = c->flags;
    ViveMEJob job = { .s = s, .last = last, .src = src, .ref = ref, .size = size,
                      .height = height, .flags = flags };
    uint64_t generation, skip;
    uint8_t state[12], minima[65*16 + 64*8];
    av_assert0(vive_mpv_me_generation((uint8_t *)c->map, sizeof(c->map), HAVE_BIGENDIAN,
                                     c->map_generation, &generation));
    c->map_generation = generation;
    uint32_t params[] = { c->xmin, c->xmax, c->ymin, c->ymax, c->map_generation,
                          c->pred_x, c->pred_y, 1 + (flags & FLAG_QPEL),
                          c->pre_pass && !small ? c->pre_penalty_factor : c->penalty_factor,
                          HAVE_BIGENDIAN };
    for (size_t i = 0; i < FF_ARRAY_ELEMS(params); i++)
        params[i] = av_le2ne32(params[i]);
    av_assert0(vive_mpv_me_epzs((uintptr_t)&job, (uint8_t *)params, sizeof(params),
                        c->current_mv_penalty - MAX_DMV, 2*MAX_DMV+1,
                        (uint8_t *)c->map, sizeof(c->map), (uint8_t *)c->score_map, sizeof(c->score_map),
                        state, sizeof(state), minima, sizeof(minima), (const uint8_t *)P, sizeof(int[10][2]),
                        c->dia_size, small, height, s->c.first_slice_line, c->pre_pass,
                        (s->c.pict_type == AV_PICTURE_TYPE_B && !(flags & FLAG_DIRECT)) ||
                        (s->mpv_flags & FF_MPV_FLAG_MV0), c->avctx->mv0_threshold,
                        s->c.mb_x, s->c.mb_y, s->c.mb_stride, s->c.end_mb_y, s->c.mb_width,
                        s->c.mb_height, c->avctx->last_predictor_count, scale, &skip));
    *mx = (int32_t)(AV_RL32(state) ^ UINT32_C(0x80000000));
    *my = (int32_t)(AV_RL32(state+4) ^ UINT32_C(0x80000000));
    if (skip)
        c->skip = 1;
    return (int32_t)(AV_RL32(state+8) ^ UINT32_C(0x80000000));
}

int ff_epzs_motion_search(MPVEncContext *s, int *mx, int *my, int P[10][2],
                          int src, int ref, const int16_t (*last)[2], int scale, int size, int height)
{
    return vive_epzs(s, mx, my, P, src, ref, last, scale, size, height, 0);
}

static int epzs_motion_search2(MPVEncContext *s, int *mx, int *my, int P[10][2],
                               int src, int ref, const int16_t (*last)[2], int scale, int size)
{
    return vive_epzs(s, mx, my, P, src, ref, last, scale, size, 8, 1);
}
