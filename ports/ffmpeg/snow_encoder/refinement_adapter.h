/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "refinement_api.h"

typedef struct SnowRefinePlane {
    int width, height, bw, bh, pitch;
    const uint8_t *input, *weights;
    uint8_t *picture;
    IDWTELEM *pred;
} SnowRefinePlane;

typedef struct SnowRefine {
    SnowEncContext *enc;
    SnowRefinePlane plane[SNOW_MAX_PLANES];
    RangeCoder saved_coder;
    uint8_t saved_state[sizeof(((SnowContext *)0)->block_state)];
    uint8_t edges[MB_SIZE * 2][MB_SIZE * 2];
    int cols, rows, penalty;
} SnowRefine;

static SnowRefine *snow_refinement(uint64_t job)
{
    return (SnowRefine *)(uintptr_t)job;
}

static const BlockNode *snow_refine_node(SnowRefine *r, uint64_t at)
{
    return at == UINT64_MAX ? &null_block : &r->enc->com.block[at];
}

bool vsrf_node(uint64_t job, uint64_t at, uint64_t *motion, uint64_t *attr)
{
    const BlockNode *b = snow_refine_node(snow_refinement(job), at);
    *motion = (uint16_t)b->mx | (uint64_t)(uint16_t)b->my << 16 | (uint64_t)b->ref << 32;
    *attr = b->color[0] | (unsigned)b->color[1] << 8 | (unsigned)b->color[2] << 16 |
            (uint64_t)b->type << 24 | (uint64_t)b->level << 32;
    return true;
}

bool vsrf_store_node(uint64_t job, uint64_t at, uint64_t motion, uint64_t attr)
{
    snow_refinement(job)->enc->com.block[at] = (BlockNode){
        .mx = motion, .my = motion >> 16, .ref = motion >> 32,
        .color = { attr, attr >> 8, attr >> 16 }, .type = attr >> 24, .level = attr >> 32,
    };
    return true;
}

bool vsrf_predict_mv(uint64_t job, uint64_t ref, uint64_t left, uint64_t top, uint64_t right,
                     uint64_t *x, uint64_t *y)
{
    SnowRefine *r = snow_refinement(job);
    int mx, my;
    pred_mv(&r->enc->com, &mx, &my, ref, snow_refine_node(r, left),
            snow_refine_node(r, top), snow_refine_node(r, right));
    *x = (int64_t)mx;
    *y = (int64_t)my;
    return true;
}

bool vsrf_plane(uint64_t job, uint64_t p, uint64_t *w, uint64_t *h, uint64_t *bw, uint64_t *bh)
{
    const SnowRefinePlane *plane = &snow_refinement(job)->plane[p];
    *w = plane->width;
    *h = plane->height;
    *bw = plane->bw;
    *bh = plane->bh;
    return true;
}

bool vsrf_clear_pred(uint64_t job, uint64_t p, uint64_t count)
{
    IDWTELEM *pred = snow_refinement(job)->plane[p].pred;
    memset(pred, 0, count * sizeof(*pred));
    return true;
}

bool vsrf_overlap(uint64_t job, uint64_t p, uint64_t off, uint64_t x, uint64_t y,
                  uint64_t bw, uint64_t bh, uint64_t bx, uint64_t by, uint64_t write_picture)
{
    static IDWTELEM zero[4096];
    SnowRefine *r = snow_refinement(job);
    const SnowRefinePlane *plane = &r->plane[p];
    ff_vive_snow_predict_window(&r->enc->com, write_picture ? zero : plane->pred + off,
               write_picture ? plane->picture : NULL, plane->weights, x, y, bw, bh,
               plane->width, plane->height, write_picture ? 0 : 2*bw, plane->pitch,
               2*bw, bx, by, write_picture, write_picture, p);
    return true;
}

bool vsrf_dc_line(uint64_t job, uint64_t p, uint64_t y, uint64_t x, uint64_t n,
                  uint64_t off, uint64_t top, uint64_t bottom, uint64_t left, uint64_t right,
                  uint64_t bw, uint64_t bh, uint64_t *product, uint64_t *norm)
{
    const SnowRefinePlane *plane = &snow_refinement(job)->plane[p];
    const size_t area = 4*bw*bw;
    return vive_snow_refine_dc_line(plane->input + y*plane->pitch + x, n, plane->weights, area,
                                    (uint8_t *)plane->pred, area*sizeof(*plane->pred), off, n,
                                    bw, bh, top, bottom, left, right, HAVE_BIGENDIAN, product, norm);
}

bool vsrf_predict(uint64_t job, uint64_t p, uint64_t at, uint64_t x, uint64_t y, uint64_t bw, uint64_t bh)
{
    SnowRefine *r = snow_refinement(job);
    const SnowRefinePlane *plane = &r->plane[p];
    SnowContext *s = &r->enc->com;
    ff_snow_pred_block(s, s->scratchbuf, r->enc->emu_edge_buffer, plane->pitch, x, y, bw, bh,
                       &s->block[at], p, plane->width, plane->height);
    return true;
}

static ptrdiff_t snow_refine_offset(const SnowRefinePlane *p, uint64_t x, uint64_t y)
{
    return (ptrdiff_t)(int64_t)x + (ptrdiff_t)(int64_t)y * p->pitch;
}

bool vsrf_blend(uint64_t job, uint64_t p, uint64_t x, uint64_t y, uint64_t ox, uint64_t oy,
                uint64_t width, uint64_t pitch)
{
    SnowRefine *r = snow_refinement(job);
    const SnowRefinePlane *plane = &r->plane[p];
    return vive_snow_refine_blend_line(r->enc->com.scratchbuf + ox + oy*plane->pitch, width,
                 r->edges[oy] + ox, width, (const uint8_t *)(plane->pred + ox + oy*pitch),
                 width*sizeof(*plane->pred), plane->picture + snow_refine_offset(plane, x, y),
                 width, width, HAVE_BIGENDIAN);
}

bool vsrf_copy_scratch(uint64_t job, uint64_t p, uint64_t x, uint64_t y, uint64_t ox, uint64_t oy,
                       uint64_t width)
{
    SnowRefine *r = snow_refinement(job);
    const SnowRefinePlane *plane = &r->plane[p];
    memcpy(plane->picture + snow_refine_offset(plane, x, y),
           r->enc->com.scratchbuf + ox + oy*plane->pitch, width);
    return true;
}

bool vsrf_copy_input(uint64_t job, uint64_t p, uint64_t x, uint64_t y, uint64_t width)
{
    const SnowRefinePlane *plane = &snow_refinement(job)->plane[p];
    ptrdiff_t off = snow_refine_offset(plane, x, y);
    memcpy(plane->picture + off, plane->input + off, width);
    return true;
}

bool vsrf_compare(uint64_t job, uint64_t p, uint64_t x, uint64_t y, uint64_t kind,
                  uint64_t h, uint64_t *distortion)
{
    SnowRefine *r = snow_refinement(job);
    const SnowRefinePlane *plane = &r->plane[p];
    const ptrdiff_t offset = snow_refine_offset(plane, x, y);
    me_cmp_func cmp = kind == FF_CMP_W53 ? ff_w53_32_c : kind == FF_CMP_W97 ? ff_w97_32_c :
                      r->enc->m.s.me.me_cmp[kind];
    *distortion = (int64_t)cmp(&r->enc->m.s, plane->input + offset, plane->picture + offset, plane->pitch, h);
    return true;
}

bool vsrf_generation(uint64_t job, uint64_t *value)
{
    *value = snow_refinement(job)->enc->me_cache_generation;
    return true;
}

bool vsrf_set_generation(uint64_t job, uint64_t value)
{
    snow_refinement(job)->enc->me_cache_generation = value;
    return true;
}

bool vsrf_clear_cache(uint64_t job)
{
    SnowEncContext *enc = snow_refinement(job)->enc;
    memset(enc->me_cache, 0, sizeof(enc->me_cache));
    return true;
}

bool vsrf_cache_entry(uint64_t job, uint64_t slot, uint64_t *value)
{
    *value = snow_refinement(job)->enc->me_cache[slot];
    return true;
}

bool vsrf_cache_write(uint64_t job, uint64_t slot, uint64_t value)
{
    snow_refinement(job)->enc->me_cache[slot] = value;
    return true;
}

bool vsrf_motion_estimate(uint64_t job, uint64_t ref, uint64_t at, uint64_t *x, uint64_t *y)
{
    const int16_t *mv = snow_refinement(job)->enc->com.ref_mvs[ref][at];
    *x = (int64_t)mv[0];
    *y = (int64_t)mv[1];
    return true;
}

bool vsrf_store_estimate(uint64_t job, uint64_t ref, uint64_t at, uint64_t x, uint64_t y)
{
    int16_t *mv = snow_refinement(job)->enc->com.ref_mvs[ref][at];
    mv[0] = x;
    mv[1] = y;
    return true;
}

bool vsrf_reference_score(uint64_t job, uint64_t ref, uint64_t at, uint64_t *score)
{
    *score = snow_refinement(job)->enc->com.ref_scores[ref][at];
    return true;
}

bool vsrf_seed(uint64_t job, uint64_t bx, uint64_t by)
{
    encode_q_branch(snow_refinement(job)->enc, 0, bx, by);
    return true;
}

bool vsrf_restore_coder(uint64_t job)
{
    SnowRefine *r = snow_refinement(job);
    SnowContext *s = &r->enc->com;
    s->c = r->saved_coder;
    memcpy(s->block_state, r->saved_state, sizeof(s->block_state));
    return true;
}

bool vsrf_log(uint64_t job, uint64_t pass, uint64_t changes)
{
    AVCodecContext *avctx = snow_refinement(job)->enc->com.avctx;
    if (pass == 25)
        av_log(avctx, AV_LOG_ERROR, "pass:4mv changed:%d\n", (int)changes);
    else
        av_log(avctx, AV_LOG_DEBUG, "pass:%d changed:%d\n", (int)pass, (int)changes);
    return true;
}

bool vsrf_edges(uint64_t job, uint64_t bw, uint64_t left, uint64_t top, uint64_t right, uint64_t bottom)
{
    SnowRefine *r = snow_refinement(job);
    return vive_snow_refine_edges(r->plane[0].weights, 4*bw*bw, (uint8_t *)r->edges, sizeof(r->edges),
                                  bw, left, top, right, bottom);
}

bool vsrf_dc(uint64_t job, uint64_t bx, uint64_t by, uint64_t p, uint64_t *color)
{
    return vive_snow_refine_dc(job, bx, by, p, snow_refinement(job)->cols, color);
}

bool vsrf_score(uint64_t job, uint64_t bx, uint64_t by, uint64_t quad, uint64_t *score)
{
    SnowRefine *r = snow_refinement(job);
    return vive_snow_refine_score(job, bx, by, 0, r->cols, r->rows, r->enc->com.avctx->me_cmp,
                                  r->penalty, quad, score);
}

bool vsrf_trial(uint64_t job, uint64_t bx, uint64_t by, uint64_t kind, uint64_t x, uint64_t y,
                uint64_t ref, uint64_t best, uint64_t *score)
{
    SnowRefine *r = snow_refinement(job);
    return vive_snow_refine_trial(job, bx, by, kind, x, y, ref, best, r->cols,
                                  (int64_t)r->enc->intra_penalty, score);
}

bool vsrf_tile(uint64_t job, uint64_t bx, uint64_t by, uint64_t pass, uint64_t *changes)
{
    SnowRefine *r = snow_refinement(job);
    SnowEncContext *enc = r->enc;
    SnowContext *s = &enc->com;
    const int dia = enc->iterative_dia_size ? enc->iterative_dia_size : FFMAX(s->avctx->dia_size, 1);
    return vive_snow_refine_tile(job, bx, by, pass, r->cols, r->rows, s->nb_planes,
                                 s->ref_frames, FFMAX(dia, 0), changes);
}

static void iterative_me(SnowEncContext *enc)
{
    SnowContext *s = &enc->com;
    const int bw = MB_SIZE >> s->block_max_depth;
    SnowRefine job = {
        .enc = enc, .saved_coder = s->c,
        .cols = s->b_width << s->block_max_depth, .rows = s->b_height << s->block_max_depth,
        .penalty = get_penalty_factor(enc->lambda, enc->lambda2, s->avctx->me_cmp),
    };
    for (int p = 0; p < s->nb_planes; p++) {
        job.plane[p] = (SnowRefinePlane){
            .width = s->plane[p].width, .height = s->plane[p].height,
            .bw = bw >> (p ? s->chroma_h_shift : 0), .bh = bw >> (p ? s->chroma_v_shift : 0),
            .pitch = s->current_picture->linesize[p], .input = s->input_picture->data[p],
            .picture = s->current_picture->data[p], .pred = enc->obmc_scratchpad + p*bw*bw*4,
            .weights = ff_obmc_tab[s->block_max_depth + (p ? s->chroma_h_shift : 0)],
        };
    }
    memcpy(job.saved_state, s->block_state, sizeof(job.saved_state));
    vive_snow_refine_motion((uintptr_t)&job, s->b_width, s->b_height, s->block_max_depth);
}
