/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "blocks_api.h"
static int encode_q_branch(SnowEncContext *, int, int, int);
static void iterative_me(SnowEncContext *);

bool vseb_node(uint64_t h, uint64_t at, uint64_t *motion, uint64_t *attr)
{
    SnowContext *s = (SnowContext *)(uintptr_t)h;
    const BlockNode *b = at == UINT64_MAX ? &null_block : &s->block[at];
    *motion = (uint16_t)b->mx | (uint64_t)(uint16_t)b->my << 16 | (uint64_t)b->ref << 32;
    *attr = b->color[0] | (uint64_t)b->color[1] << 8 | (uint64_t)b->color[2] << 16 |
            (uint64_t)b->type << 24 | (uint64_t)b->level << 32;
    return true;
}
bool vseb_set_node(uint64_t h, uint64_t at, uint64_t x, uint64_t y, uint64_t ref,
                   uint64_t rgb, uint64_t kind, uint64_t level)
{
    SnowContext *s = (SnowContext *)(uintptr_t)h;
    s->block[at] = (BlockNode){ .mx=x, .my=y, .ref=ref, .color={rgb,rgb>>8,rgb>>16},
                                .type=kind, .level=level };
    return true;
}
bool vseb_code(uint64_t coder, uint64_t model, uint64_t index, uint64_t kind, uint64_t value)
{
    RangeCoder *c = (RangeCoder *)(uintptr_t)coder;
    uint8_t *p = (uint8_t *)(uintptr_t)model + index;
    if (kind == 0) put_rac(c,p,value);
    else put_symbol(c,p,(int32_t)value,kind == 1);
    return true;
}
static void encode_q_branch2(SnowContext *s, int level, int x, int y)
{
    vive_snow_encode_tree((uintptr_t)s,(uintptr_t)&s->c,(uintptr_t)s->block_state,x,y,level,
                         s->b_width << s->block_max_depth,s->block_max_depth,s->keyframe,
                         s->ref_frames,s->nb_planes,HAVE_BIGENDIAN,
                         (const uint8_t *)ff_scale_mv_ref,sizeof(ff_scale_mv_ref));
}
bool vseb_refine(uint64_t h) { iterative_me((SnowEncContext *)(uintptr_t)h); return true; }
bool vseb_room(uint64_t h, uint64_t *room)
{
    const RangeCoder *c = &((SnowEncContext *)(uintptr_t)h)->com.c;
    *room = (uint64_t)(int64_t)(c->bytestream_end - c->bytestream);
    return true;
}
bool vseb_overflow(uint64_t h)
{
    av_log(((SnowEncContext *)(uintptr_t)h)->com.avctx, AV_LOG_ERROR, "encoded frame too large\n");
    return true;
}
bool vseb_wire(uint64_t h, uint64_t x, uint64_t y)
{
    encode_q_branch2(&((SnowEncContext *)(uintptr_t)h)->com,0,x,y);
    return true;
}
bool vseb_search(uint64_t h, uint64_t x, uint64_t y)
{
    encode_q_branch((SnowEncContext *)(uintptr_t)h,0,x,y);
    return true;
}
static void encode_blocks(SnowEncContext *enc, int search)
{
    SnowContext *s = &enc->com;
    vive_snow_encode_blocks((uintptr_t)enc,s->b_width,s->b_height,s->keyframe,
                            enc->motion_est == FF_ME_ITER,search);
}
