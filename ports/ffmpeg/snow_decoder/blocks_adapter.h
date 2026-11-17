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

typedef struct SnowSlicePrediction {
    SnowContext *s;
    slice_buffer *slices;
    IDWTELEM *plane_residual;
    int plane;
} SnowSlicePrediction;

bool vsdp_key_row(uint64_t job, uint64_t y, uint64_t w, uint64_t add)
{
    SnowSlicePrediction *p = (SnowSlicePrediction *)(uintptr_t)job;
    AVFrame *frame = p->s->current_picture;
    IDWTELEM *line = p->slices ? p->slices->line[y] : p->plane_residual + y*w;
    uint8_t *pixels = add ? frame->data[p->plane] + (ptrdiff_t)y*frame->linesize[p->plane] : NULL;
    return vive_snow_key_line((uint8_t *)line, sizeof(*line)*w, pixels, add ? w : 0,
                             w, add, HAVE_BIGENDIAN);
}

bool vsdp_predict(uint64_t job, uint64_t at, uint64_t slot, uint64_t step,
                  uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    SnowSlicePrediction *p = (SnowSlicePrediction *)(uintptr_t)job;
    SnowContext *s = p->s;
    uint8_t *scratch = s->scratchbuf;
    ff_snow_pred_block(s, scratch + (3 + (ptrdiff_t)slot)*(ptrdiff_t)step, scratch,
                       s->current_picture->linesize[p->plane], x, y, w, h, &s->block[at],
                       p->plane, s->plane[p->plane].width, s->plane[p->plane].height);
    return true;
}

bool vsdp_blend(uint64_t job, uint64_t slots, uint64_t step, uint64_t mask,
                uint64_t offset, uint64_t pitch, uint64_t x, uint64_t y,
                uint64_t w, uint64_t h, uint64_t add)
{
    SnowSlicePrediction *p = (SnowSlicePrediction *)(uintptr_t)job;
    SnowContext *s = p->s;
    AVFrame *frame = s->current_picture;
    const int stride = frame->linesize[p->plane];
    uint8_t *blocks[4];
    for (int i = 0; i < 4; i++)
        blocks[i] = s->scratchbuf + (3 + (ptrdiff_t)(slots >> (2*i) & 3))*(ptrdiff_t)step;
    const uint8_t *weights = ff_obmc_tab[mask] + offset;
    uint8_t *dst = frame->data[p->plane] + x + (ptrdiff_t)y*stride;
    if (p->slices) {
        s->dwt.inner_add_yblock(weights, pitch, blocks, w, h, x, y, stride, p->slices, add, dst);
    } else {
        /* The debug picture has contiguous transform rows. The same blend
         * kernel can borrow those rows through a zero-origin slice view. */
        IDWTELEM *lines[MB_SIZE];
        slice_buffer view = { .line = lines };
        for (int row = 0; row < h; row++)
            lines[row] = p->plane_residual + (y + row)*s->plane[p->plane].width + x;
        ff_snow_inner_add_yblock(weights, pitch, blocks, w, h, 0, 0, stride, &view, add, dst);
    }
    return true;
}

bool vsdp_export(uint64_t job, uint64_t w, uint64_t h, uint64_t x, uint64_t y,
                 uint64_t mx, uint64_t my, uint64_t sx, uint64_t sy, uint64_t source)
{
    SnowSlicePrediction *p = (SnowSlicePrediction *)(uintptr_t)job;
    AVMotionVector *m = &p->s->avmv[p->s->avmv_index++];
    m->w = w; m->h = h; m->dst_x = x; m->dst_y = y;
    m->motion_x = mx; m->motion_y = my; m->motion_scale = 8;
    m->src_x = sx; m->src_y = sy; m->source = source; m->flags = 0;
    return true;
}

static void snow_predict_rows(SnowContext *s, slice_buffer *slices, IDWTELEM *buffer,
                              int plane, int add, unsigned first, unsigned end)
{
    SnowSlicePrediction job = { s, slices, buffer, plane };
    vive_snow_predict_slice((uintptr_t)&job, (uintptr_t)s, plane, add, first, end,
        s->b_width, s->b_height, s->block_max_depth, s->chroma_h_shift, s->chroma_v_shift,
        s->plane[plane].width, s->plane[plane].height, (uint64_t)(int64_t)s->current_picture->linesize[plane],
        s->keyframe || (s->avctx->debug & 512), slices && s->avmv, s->mv_scale);
}

static void predict_slice_buffered(SnowContext *s, slice_buffer *sb, IDWTELEM *buffer,
                                   int plane, int add, int y)
{
    snow_predict_rows(s, sb, buffer, plane, add, y, y + 1);
}

static void snow_predict_debug_plane(SnowContext *s, int plane)
{
    snow_predict_rows(s, NULL, s->spatial_idwt_buffer, plane, 1, 0,
                      (s->b_height << s->block_max_depth) + 1);
}
