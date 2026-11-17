/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "search_api.h"
static int encode_q_branch(SnowEncContext *, int, int, int);
static int snow_search_motion(SnowEncContext *, int, int, int, int *, int *, int *);
static void snow_search_intra(SnowEncContext *, int, int, int, int *, int *, int *, int *);

typedef struct SnowCandidate {
    RangeCoder coder;
    uint8_t bytes[1024];
    uint8_t model[sizeof(((SnowContext *)0)->block_state)];
} SnowCandidate;
typedef struct SnowSearchBranch {
    SnowEncContext *enc;
    uint8_t *dest, *origin;
    SnowCandidate choice[2];
} SnowSearchBranch;

static SnowSearchBranch *snow_search_branch(uint64_t h) { return (SnowSearchBranch *)(uintptr_t)h; }
bool vses_motion(uint64_t h, uint64_t level, uint64_t x, uint64_t y,
                 uint64_t *score, uint64_t *vx, uint64_t *vy, uint64_t *ref)
{
    int mx, my, chosen;
    *score = (int64_t)snow_search_motion(snow_search_branch(h)->enc,level,x,y,&mx,&my,&chosen);
    *vx=(int64_t)mx; *vy=(int64_t)my; *ref=chosen;
    return true;
}
bool vses_intra(uint64_t h, uint64_t level, uint64_t x, uint64_t y,
                uint64_t *l, uint64_t *cb, uint64_t *cr, uint64_t *score)
{
    int a,b,c,distortion;
    snow_search_intra(snow_search_branch(h)->enc,level,x,y,&a,&b,&c,&distortion);
    *l=a; *cb=b; *cr=c; *score=(int64_t)distortion;
    return true;
}
bool vses_checkpoint(uint64_t h, uint64_t mode, uint64_t *coder, uint64_t *model)
{
    SnowSearchBranch *j = snow_search_branch(h);
    SnowCandidate *t = &j->choice[mode];
    SnowContext *s = &j->enc->com;
    t->coder = s->c;
    t->coder.bytestream = t->coder.bytestream_start = t->bytes;
    memcpy(t->model,s->block_state,sizeof(t->model));
    *coder=(uintptr_t)&t->coder; *model=(uintptr_t)t->model;
    return true;
}
bool vses_counter(uint64_t h, uint64_t *written, uint64_t *outstanding, uint64_t *held, uint64_t *range)
{
    RangeCoder *c = (RangeCoder *)(uintptr_t)h;
    *written=c->bytestream-c->bytestream_start; *outstanding=c->outstanding_count;
    *held=c->outstanding_byte>=0; *range=c->range;
    return true;
}
bool vses_commit(uint64_t h, uint64_t mode)
{
    SnowSearchBranch *j = snow_search_branch(h);
    SnowContext *s = &j->enc->com;
    const SnowCandidate *t = &j->choice[mode];
    size_t used = t->coder.bytestream-t->bytes;
    memcpy(j->dest,t->bytes,used);
    s->c=t->coder;
    s->c.bytestream_start=j->origin;
    s->c.bytestream=j->dest+used;
    memcpy(s->block_state,t->model,sizeof(t->model));
    return true;
}
bool vses_scene(uint64_t h, uint64_t delta)
{
    snow_search_branch(h)->enc->m.s.me.scene_change_score += (int32_t)delta;
    return true;
}
bool vses_child(uint64_t h, uint64_t level, uint64_t x, uint64_t y, uint64_t *cost)
{
    *cost=(int64_t)encode_q_branch(snow_search_branch(h)->enc,level,x,y);
    return true;
}
static int encode_q_branch(SnowEncContext *enc, int level, int x, int y)
{
    SnowContext *s = &enc->com;
    SnowSearchBranch job;
    uint64_t cost;
    job.enc=enc; job.dest=s->c.bytestream; job.origin=s->c.bytestream_start;
    return vive_snow_search_tree((uintptr_t)&job,(uintptr_t)s,(uintptr_t)&s->c,(uintptr_t)s->block_state,
            level,x,y,s->b_width<<s->block_max_depth,s->block_max_depth,s->keyframe,s->ref_frames,
            s->nb_planes,(int64_t)enc->lambda2,(int64_t)enc->m.s.c.qscale,HAVE_BIGENDIAN,
            (const uint8_t *)ff_scale_mv_ref,sizeof(ff_scale_mv_ref),&cost) ? (int32_t)cost : AVERROR_BUG;
}
