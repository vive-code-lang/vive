/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP56, Copyright (C) 2006 Aurelien Jacobs <aurel@gnuage.org>. */
static inline VP56Context *vp56_context(uint64_t handle) { return (void *)(uintptr_t)handle; }
static inline uint8_t *vp56_pixels(uint64_t plane, uint64_t offset)
{
    return (uint8_t *)(uintptr_t)plane + (ptrdiff_t)offset;
}

bool ff_vp56_mark_interlaced(uint64_t ctx, uint64_t probability)
{
    VP56Context *s = vp56_context(ctx);
    s->frames[VP56_FRAME_CURRENT]->flags |= AV_FRAME_FLAG_INTERLACED;
    s->il_prob = probability;
    return true;
}

bool ff_vp56_set_field(uint64_t ctx, uint64_t field)
{
    vp56_context(ctx)->il_block = field;
    return true;
}

bool ff_vp56_reset_dc(uint64_t ctx, uint64_t chroma)
{
    VP56Context *s = vp56_context(ctx);
    memset(s->prev_dc, 0, sizeof(s->prev_dc));
    s->prev_dc[1][VP56_FRAME_CURRENT] = s->prev_dc[2][VP56_FRAME_CURRENT] = chroma;
    return true;
}

bool ff_vp56_clear_reference(uint64_t ctx, uint64_t above, uint64_t index, uint64_t ref)
{
    VP56Context *s = vp56_context(ctx);
    VP56RefDc *slots = above ? s->above_blocks : s->left_block;
    slots[index] = (VP56RefDc){ .ref_frame = (int)ref };
    return true;
}

bool ff_vp56_reset_row(uint64_t ctx, uint64_t last)
{
    VP56Context *s = vp56_context(ctx);
    memset(s->coeff_ctx, 0, sizeof(s->coeff_ctx));
    memset(s->coeff_ctx_last, last, sizeof(s->coeff_ctx_last));
    return true;
}

bool ff_vp56_position(uint64_t ctx, uint64_t b, uint64_t above, uint64_t offset)
{
    VP56Context *s = vp56_context(ctx);
    s->above_block_idx[b] = above;
    s->block_offset[b] = offset;
    return true;
}

bool ff_vp56_advance_block(uint64_t ctx, uint64_t b, uint64_t step, uint64_t pixels)
{
    VP56Context *s = vp56_context(ctx);
    s->above_block_idx[b] += step;
    s->block_offset[b] += pixels;
    return true;
}

bool ff_vp56_decode_vectors(uint64_t ctx, uint64_t row, uint64_t col, uint64_t *kind)
{
    *kind = vp56_decode_mv(vp56_context(ctx), row, col);
    return true;
}

bool ff_vp56_conceal_vectors(uint64_t ctx, uint64_t row, uint64_t col, uint64_t *kind)
{
    *kind = vp56_conceal_mv(vp56_context(ctx), row, col);
    return true;
}

bool ff_vp56_read_coefficients(uint64_t ctx, uint64_t *status)
{
    VP56Context *s = vp56_context(ctx);
    *status = (int64_t)s->parse_coeff(s);
    return true;
}

bool ff_vp56_set_clean(uint64_t ctx)
{
    vp56_context(ctx)->have_undamaged_frame = 1;
    return true;
}

bool ff_vp56_discard(uint64_t ctx)
{
    vp56_context(ctx)->discard_frame = 1;
    return true;
}

bool ff_vp56_render_start(uint64_t ctx, uint64_t ref, uint64_t *valid, uint64_t *field,
                          uint64_t *pitch, uint64_t *edge, uint64_t *deblock,
                          uint64_t *vp5, uint64_t *filtered, uint64_t *quant,
                          uint64_t *skip, uint64_t *key)
{
    VP56Context *s = vp56_context(ctx);
    *valid = !!s->frames[ref]->data[0];
    *field = s->interlaced && s->il_block;
    *pitch = s->stride[0]; *edge = (uintptr_t)s->edge_emu_buffer;
    *deblock = s->deblock_filtering;
    *vp5 = s->avctx->codec->id == AV_CODEC_ID_VP5;
    *filtered = !!s->filter; *quant = s->quantizer;
    *skip = (int64_t)s->avctx->skip_loop_filter;
    *key = !!(s->frames[VP56_FRAME_CURRENT]->flags & AV_FRAME_FLAG_KEY);
    return true;
}

bool ff_vp56_predict_dc(uint64_t ctx, uint64_t ref)
{
    vp56_add_predictors_dc(vp56_context(ctx), ref);
    return true;
}

bool ff_vp56_block_layout(uint64_t ctx, uint64_t b, uint64_t plane, uint64_t ref,
                          uint64_t *src, uint64_t *dst, uint64_t *width, uint64_t *height,
                          uint64_t *stride, uint64_t *pos, uint64_t *selector)
{
    VP56Context *s = vp56_context(ctx);
    *src = (uintptr_t)s->frames[ref]->data[plane];
    *dst = (uintptr_t)s->frames[VP56_FRAME_CURRENT]->data[plane];
    *width = s->plane_width[plane]; *height = s->plane_height[plane];
    *stride = s->stride[plane]; *pos = (int64_t)s->block_offset[b];
    *selector = s->idct_selector[b];
    return true;
}

bool ff_vp56_block_vector(uint64_t ctx, uint64_t b, uint64_t *mx, uint64_t *my, uint64_t *divisor)
{
    VP56Context *s = vp56_context(ctx);
    *mx = (int64_t)s->mv[b].x; *my = (int64_t)s->mv[b].y;
    *divisor = s->vp56_coord_div[b];
    return true;
}

bool ff_vp56_extend_edge(uint64_t ctx, uint64_t src, uint64_t pos, uint64_t stride, uint64_t x,
                         uint64_t y, uint64_t width, uint64_t height, uint64_t rows)
{
    VP56Context *s = vp56_context(ctx);
    s->vdsp.emulated_edge_mc(s->edge_emu_buffer, vp56_pixels(src, pos), (ptrdiff_t)stride,
                             (ptrdiff_t)stride, 12, rows, (int)x, (int)y, width, height);
    return true;
}

bool ff_vp56_copy_pixels(uint64_t ctx, uint64_t dst, uint64_t offset, uint64_t src,
                         uint64_t pos, uint64_t stride, uint64_t wide, uint64_t rows)
{
    VP56Context *s = vp56_context(ctx);
    s->hdsp.put_pixels_tab[1 - wide][0](vp56_pixels(dst, offset), vp56_pixels(src, pos),
                                       (ptrdiff_t)stride, rows);
    return true;
}

bool ff_vp56_filter_edge(uint64_t ctx, uint64_t src, uint64_t pos, uint64_t stride,
                         uint64_t primitive, uint64_t threshold)
{
    VP56Context *s = vp56_context(ctx);
    uint8_t *p = vp56_pixels(src, pos);
    int *bounds = s->bounding_values_array + 127;
    switch (primitive) {
    case 0: ff_vp3dsp_h_loop_filter_12(p, stride, bounds); break;
    case 1: ff_vp3dsp_v_loop_filter_12(p, stride, bounds); break;
    case 2: s->vp5dsp.edge_filter_hor(p, stride, threshold); break;
    case 3: s->vp5dsp.edge_filter_ver(p, stride, threshold); break;
    }
    return true;
}

bool ff_vp56_interpolate(uint64_t ctx, uint64_t b, uint64_t dst, uint64_t offset, uint64_t src,
                         uint64_t pos, uint64_t next, uint64_t stride, uint64_t mask, uint64_t filtered)
{
    VP56Context *s = vp56_context(ctx);
    uint8_t *dest = vp56_pixels(dst, offset);
    if (filtered)
        s->filter(s, dest, (void *)(uintptr_t)src, (int)pos, (int)next, (ptrdiff_t)stride,
                  s->mv[b], mask, s->filter_selection, b < 4);
    else
        s->vp3dsp.put_no_rnd_pixels_l2(dest, vp56_pixels(src, pos), vp56_pixels(src, next),
                                       (ptrdiff_t)stride, 8);
    return true;
}

bool ff_vp56_inverse(uint64_t ctx, uint64_t b, uint64_t dst, uint64_t offset,
                     uint64_t stride, uint64_t primitive)
{
    VP56Context *s = vp56_context(ctx);
    uint8_t *dest = vp56_pixels(dst, offset);
    int16_t *coeff = s->block_coeff[b];
    switch (primitive) {
    case 0: s->vp3dsp.idct_put(dest, stride, coeff); break;
    case 1: ff_vp3dsp_idct10_put(dest, stride, coeff); break;
    case 2: s->vp3dsp.idct_add(dest, stride, coeff); break;
    case 3: ff_vp3dsp_idct10_add(dest, stride, coeff); break;
    case 4: s->vp3dsp.idct_dc_add(dest, stride, coeff); break;
    }
    return true;
}

bool ff_vp56_clear_chroma(uint64_t ctx)
{
    VP56Context *s = vp56_context(ctx);
    s->block_coeff[4][0] = s->block_coeff[5][0] = 0;
    return true;
}

static int ff_vp56_decode_mbs(AVCodecContext *avctx, void *data, int jobnr, int threadnr)
{
    VP56Context *s0 = avctx->priv_data, *s = jobnr ? s0->alpha_context : s0;
    AVFrame *p = s->frames[VP56_FRAME_CURRENT];
    size_t bytes = (size_t)s->mb_width * s->mb_height * sizeof(*s->macroblocks);
    uint64_t status;
    return vive_vp56_run_plane((uintptr_t)s, jobnr, !!(p->flags & AV_FRAME_FLAG_KEY),
                               s->golden_frame, (uint8_t *)s->macroblocks, bytes,
                               sizeof(*s->macroblocks), offsetof(VP56Macroblock, type),
                               s->mb_width, s->mb_height, s->flip < 0, p->linesize[0], p->linesize[1],
                               s->interlaced, s->have_undamaged_frame, avctx->error_concealment,
                               AVERROR_INVALIDDATA, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
