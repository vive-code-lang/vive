/* SPDX-License-Identifier: LGPL-2.1-or-later */

bool vsdb_input(uint64_t ctx, uint64_t *available)
{
    RangeCoder *c = &vsd_context(ctx)->c;
    *available = c->bytestream < c->bytestream_end;
    return true;
}

bool vsdb_code(uint64_t ctx, uint64_t offset, uint64_t kind, uint64_t sign, uint64_t *value)
{
    SnowContext *s = vsd_context(ctx);
    *value = (uint32_t)snow_read(&s->c, s->block_state + offset, kind, sign);
    return true;
}

bool vsdb_node(uint64_t ctx, uint64_t at, uint64_t *motion, uint64_t *attr)
{
    const BlockNode *b = &vsd_context(ctx)->block[at];
    *motion = (uint16_t)b->mx | (uint64_t)(uint16_t)b->my << 16 | (uint64_t)b->ref << 32;
    *attr = b->color[0] | (unsigned)b->color[1] << 8 | (unsigned)b->color[2] << 16 |
            (uint64_t)b->type << 24 | (uint64_t)b->level << 32;
    return true;
}

bool vsdb_store(uint64_t ctx, uint64_t at, uint64_t mx, uint64_t my, uint64_t ref,
                uint64_t rgb, uint64_t kind, uint64_t level)
{
    vsd_context(ctx)->block[at] = (BlockNode){
        .mx = mx, .my = my, .ref = ref, .type = kind, .level = level,
        .color = { rgb, rgb >> 8, rgb >> 16 },
    };
    return true;
}

bool vsdb_invalid_reference(uint64_t ctx)
{
    av_log(vsd_context(ctx)->avctx, AV_LOG_ERROR, "Invalid ref\n");
    return true;
}

static int decode_blocks(SnowContext *s)
{
    uint64_t result;
    return vive_snow_decode_blocks((uintptr_t)s, (const uint8_t *)ff_scale_mv_ref, sizeof(ff_scale_mv_ref),
                s->b_width, s->b_height, s->block_max_depth, s->keyframe, s->ref_frames, s->nb_planes,
                HAVE_BIGENDIAN, (uint32_t)AVERROR_INVALIDDATA, &result) ? (int32_t)result : AVERROR_BUG;
}

static void predict_slice_buffered(SnowContext *s, slice_buffer *sb, IDWTELEM *buffer,
                                   int plane, int add, int row)
{
    ff_vive_snow_predict_slice_buffered(s,sb,buffer,plane,add,row);
}
static void snow_predict_debug_plane(SnowContext *s, int plane)
{
    ff_vive_snow_predict_plane(s,s->spatial_idwt_buffer,plane,1);
}
