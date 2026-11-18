/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "search_setup_api.h"

typedef struct SnowEpzs {
    SnowEncContext *enc;
    int predictors[10][2];
    int16_t previous[3][2];
} SnowEpzs;

static SnowEpzs *snow_epzs(uint64_t job)
{
    return (SnowEpzs *)(uintptr_t)job;
}

bool vses_node(uint64_t job, uint64_t at, uint64_t *motion)
{
    const BlockNode *b = at == UINT64_MAX ? &null_block : &snow_epzs(job)->enc->com.block[at];
    *motion = (uint16_t)b->mx | (uint64_t)(uint16_t)b->my << 16;
    return true;
}

bool vses_parameters(uint64_t job, uint64_t *lambda, uint64_t *lambda2, uint64_t *cmp,
                     uint64_t *subcmp, uint64_t *mbcmp)
{
    SnowEncContext *enc = snow_epzs(job)->enc;
    const AVCodecContext *avctx = enc->m.s.me.avctx;
    *lambda = (int64_t)enc->lambda;
    *lambda2 = (int64_t)enc->lambda2;
    *cmp = avctx->me_cmp;
    *subcmp = avctx->me_sub_cmp;
    *mbcmp = avctx->mb_cmp;
    return true;
}

bool vses_strides(uint64_t job, uint64_t *pitch, uint64_t *chroma, uint64_t *ref_pitch,
                  uint64_t *ref_chroma, uint64_t *hs, uint64_t *vs)
{
    SnowEncContext *enc = snow_epzs(job)->enc;
    SnowContext *s = &enc->com;
    *pitch = s->current_picture->linesize[0];
    *chroma = s->current_picture->linesize[1];
    *ref_pitch = enc->m.s.me.stride;
    *ref_chroma = enc->m.s.me.uvstride;
    *hs = s->chroma_h_shift;
    *vs = s->chroma_v_shift;
    return true;
}

bool vses_limits(uint64_t job, uint64_t xmin, uint64_t xmax, uint64_t ymin, uint64_t ymax,
                 uint64_t penalty, uint64_t sub_penalty, uint64_t mb_penalty)
{
    MPVEncContext *s = &snow_epzs(job)->enc->m.s;
    MotionEstContext *c = &s->me;
    s->c.mb_stride = 2;
    s->c.mb_x = s->c.mb_y = c->skip = 0;
    s->f_code = 1;
    c->current_mv_penalty = c->mv_penalty[s->f_code] + MAX_DMV;
    c->xmin = xmin;
    c->xmax = xmax;
    c->ymin = ymin;
    c->ymax = ymax;
    c->penalty_factor = penalty;
    c->sub_penalty_factor = sub_penalty;
    c->mb_penalty_factor = mb_penalty;
    return true;
}

bool vses_predictors(uint64_t job, uint64_t left, uint64_t top, uint64_t right,
                     uint64_t median, uint64_t center)
{
    SnowEpzs *search = snow_epzs(job);
    const uint64_t vectors[] = {left, top, right, median};
    for (int i = 0; i < 4; i++) {
        search->predictors[1+i][0] = (int16_t)vectors[i];
        search->predictors[1+i][1] = (int16_t)(vectors[i] >> 16);
    }
    search->enc->m.s.me.pred_x = (int16_t)center;
    search->enc->m.s.me.pred_y = (int16_t)(center >> 16);
    return true;
}

bool vses_previous(uint64_t job, uint64_t current, uint64_t right, uint64_t bottom)
{
    SnowEpzs *search = snow_epzs(job);
    const uint64_t vectors[] = {current, right, bottom};
    for (int i = 0; i < 3; i++) {
        search->previous[i][0] = (int16_t)vectors[i];
        search->previous[i][1] = (int16_t)(vectors[i] >> 16);
    }
    return true;
}

bool vses_reference(uint64_t job, uint64_t ref, uint64_t p, uint64_t src_offset, uint64_t ref_offset)
{
    SnowEncContext *enc = snow_epzs(job)->enc;
    SnowContext *s = &enc->com;
    const uint8_t *src = s->input_picture->data[p];
    const uint8_t *dst = s->last_picture[ref]->data[p];
    enc->m.s.me.src[0][p] = src ? src + src_offset : NULL;
    enc->m.s.me.ref[0][p] = dst ? dst + ref_offset : NULL;
    return true;
}

bool vses_epzs(uint64_t job, uint64_t scale, uint64_t level, uint64_t width,
               uint64_t *x, uint64_t *y, uint64_t *score)
{
    SnowEpzs *search = snow_epzs(job);
    int mx, my;
    *score = (int64_t)ff_epzs_motion_search(&search->enc->m.s, &mx, &my, search->predictors,
                                            0, 0, search->previous, scale, level, width);
    *x = (int64_t)mx;
    *y = (int64_t)my;
    return true;
}

bool vses_subpel(uint64_t job, uint64_t x, uint64_t y, uint64_t score, uint64_t level,
                 uint64_t width, uint64_t *vx, uint64_t *vy)
{
    MPVEncContext *s = &snow_epzs(job)->enc->m.s;
    int mx = x, my = y;
    s->me.sub_motion_search(s, &mx, &my, score, 0, 0, level, width);
    *vx = (int64_t)mx;
    *vy = (int64_t)my;
    return true;
}

bool vses_score(uint64_t job, uint64_t x, uint64_t y, uint64_t level, uint64_t width, uint64_t *value)
{
    *value = (int64_t)ff_get_mb_score(&snow_epzs(job)->enc->m.s, x, y, 0, 0, level, width, 0);
    return true;
}

bool vses_store(uint64_t job, uint64_t ref, uint64_t at, uint64_t x, uint64_t y, uint64_t score)
{
    SnowContext *s = &snow_epzs(job)->enc->com;
    if (s->ref_mvs[ref]) {
        s->ref_mvs[ref][at][0] = x;
        s->ref_mvs[ref][at][1] = y;
        s->ref_scores[ref][at] = score;
    }
    return true;
}

bool vses_samples(uint64_t job, uint64_t p, uint64_t at, uint64_t pitch, uint64_t width,
                  uint64_t height, uint64_t squares, uint64_t *sum, uint64_t *norm)
{
    const uint8_t *base = snow_epzs(job)->enc->com.input_picture->data[p];
    return vive_snow_search_samples(base + at, (height-1)*pitch+width, pitch, width, height, squares, sum, norm);
}

static inline int get_penalty_factor(int lambda, int lambda2, int type)
{
    uint64_t result;
    vive_snow_search_penalty((int64_t)lambda, (int64_t)lambda2, type, &result);
    return (int32_t)result;
}

static int snow_search_motion(SnowEncContext *enc, int level, int x, int y, int *mx, int *my, int *best_ref)
{
    SnowContext *s = &enc->com;
    SnowEpzs search = { .enc = enc };
    uint64_t vx, vy, ref, score;
    vive_snow_search_motion((uintptr_t)&search, level, x, y, s->b_width << s->block_max_depth,
        s->b_height << s->block_max_depth, s->block_max_depth, !!(s->avctx->flags & AV_CODEC_FLAG_QPEL),
        MAX_MV, s->ref_frames, &vx, &vy, &ref, &score);
    *mx = (int32_t)vx;
    *my = (int32_t)vy;
    *best_ref = ref;
    return (int32_t)score;
}

static void snow_search_intra(SnowEncContext *enc, int level, int x, int y, int *l, int *cb, int *cr, int *iscore)
{
    SnowEpzs search = { .enc = enc };
    uint64_t y_mean, u_mean, v_mean, variance;
    vive_snow_search_intra((uintptr_t)&search, level, x, y, enc->com.nb_planes,
                           &y_mean, &u_mean, &v_mean, &variance);
    *l = y_mean;
    *cb = u_mean;
    *cr = v_mean;
    *iscore = variance;
}
