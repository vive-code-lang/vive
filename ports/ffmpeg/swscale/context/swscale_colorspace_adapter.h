/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SwcMatrices { const int *in, *out; } SwcMatrices;
typedef struct SwcReply {
    int **in, **out;
    int *sr, *dr, *b, *c, *s;
} SwcReply;

bool ff_vive_swc_slices(uint64_t ctx, uint64_t *count)
{
    *count = swc_internal(ctx)->nb_slice_ctx; return true;
}

bool ff_vive_swc_child(uint64_t ctx, uint64_t i, uint64_t *out)
{
    *out = (uintptr_t)swc_internal(ctx)->slice_ctx[i]; return true;
}

bool ff_vive_swc_prepare(uint64_t ctx, uint64_t *code)
{
    *code = (uint32_t)handle_formats(swc_public(ctx)); return true;
}

bool ff_vive_swc_formats(uint64_t ctx, uint64_t *sf, uint64_t *df,
                         uint64_t *sy, uint64_t *dy, uint64_t *sa,
                         uint64_t *da, uint64_t *wide)
{
    SwsContext *s = swc_public(ctx);
    *sf = s->src_format; *df = s->dst_format;
    *sy = !range_override_needed(s->src_format);
    *dy = !range_override_needed(s->dst_format);
    *sa = !!isALPHA(s->src_format); *da = !!isALPHA(s->dst_format);
    *wide = isNBPS(s->dst_format) || is16BPS(s->dst_format);
    return true;
}

bool ff_vive_swc_state(uint64_t ctx, uint64_t *sr, uint64_t *dr, uint64_t *b,
                       uint64_t *contrast, uint64_t *sat)
{
    SwsInternal *c = swc_internal(ctx);
    *sr = (uint32_t)c->opts.src_range; *dr = (uint32_t)c->opts.dst_range;
    *b = (uint32_t)c->brightness; *contrast = (uint32_t)c->contrast;
    *sat = (uint32_t)c->saturation;
    return true;
}

bool ff_vive_swc_compare(uint64_t ctx, uint64_t request, uint64_t which, uint64_t *equal)
{
    SwsInternal *c = swc_internal(ctx);
    const SwcMatrices *m = (const SwcMatrices *)(uintptr_t)request;
    const int *a[] = {c->srcColorspaceTable, c->dstColorspaceTable, c->srcColorspaceTable};
    const int *b[] = {m->in, m->out, c->dstColorspaceTable};
    return vive_swc_equal_table((const uint8_t *)a[which], sizeof(c->srcColorspaceTable),
                                (const uint8_t *)b[which], sizeof(c->dstColorspaceTable), equal);
}

bool ff_vive_swc_publish(uint64_t ctx, uint64_t request, uint64_t sr, uint64_t dr,
                         uint64_t bright, uint64_t contrast, uint64_t sat)
{
    SwsInternal *c = swc_internal(ctx);
    const SwcMatrices *m = (const SwcMatrices *)(uintptr_t)request;
    memmove(c->srcColorspaceTable, m->in, sizeof(c->srcColorspaceTable));
    memmove(c->dstColorspaceTable, m->out, sizeof(c->dstColorspaceTable));
    c->brightness = (int)bright; c->contrast = (int)contrast; c->saturation = (int)sat;
    c->opts.src_range = (int)sr; c->opts.dst_range = (int)dr;
    return true;
}

bool ff_vive_swc_range_convert(uint64_t ctx)
{
    ff_sws_init_range_convert(swc_internal(ctx)); return true;
}

bool ff_vive_swc_depths(uint64_t ctx)
{
    SwsInternal *c = swc_internal(ctx);
    c->dstFormatBpp = av_get_bits_per_pixel(av_pix_fmt_desc_get(c->opts.dst_format));
    c->srcFormatBpp = av_get_bits_per_pixel(av_pix_fmt_desc_get(c->opts.src_format));
    return true;
}

bool ff_vive_swc_main_stage(uint64_t ctx, uint64_t *address)
{
    SwsInternal *c = swc_internal(ctx);
    *address = (uintptr_t)c->cascaded_context[c->cascaded_mainindex]; return true;
}

bool ff_vive_swc_first_stage(uint64_t ctx, uint64_t *address)
{
    *address = (uintptr_t)swc_internal(ctx)->cascaded_context[0]; return true;
}

bool ff_vive_swc_delegate(uint64_t ctx, uint64_t request, uint64_t sr, uint64_t dr,
                          uint64_t b, uint64_t c, uint64_t s, uint64_t *code)
{
    const SwcMatrices *m = (const SwcMatrices *)(uintptr_t)request;
    *code = (uint32_t)sws_setColorspaceDetails(swc_public(ctx), m->in, sr, m->out, dr, b, c, s);
    return true;
}

bool ff_vive_swc_dimensions(uint64_t ctx, uint64_t *sw, uint64_t *sh,
                            uint64_t *dw, uint64_t *dh)
{
    const SwsContext *s = swc_public(ctx);
    *sw = (uint32_t)s->src_w; *sh = (uint32_t)s->src_h;
    *dw = (uint32_t)s->dst_w; *dh = (uint32_t)s->dst_h;
    return true;
}

bool ff_vive_swc_rgb_format(uint64_t wide, uint64_t alpha, uint64_t *format)
{
    static const enum AVPixelFormat rgb[2][2] = {
        { AV_PIX_FMT_BGR24, AV_PIX_FMT_BGRA }, { AV_PIX_FMT_BGR48, AV_PIX_FMT_BGRA64 }
    };
    *format = rgb[wide][alpha]; return true;
}

bool ff_vive_swc_intermediate(uint64_t ctx, uint64_t width, uint64_t height,
                              uint64_t format, uint64_t *code)
{
    SwsInternal *c = swc_internal(ctx);
    av_log(c, AV_LOG_VERBOSE, "YUV color matrix differs for YUV->YUV, using intermediate RGB to convert\n");
    *code = (uint32_t)av_image_alloc(c->cascaded_tmp[0], c->cascaded_tmpStride[0], width, height, format, 64);
    return true;
}

bool ff_vive_swc_make_stage(uint64_t ctx, uint64_t index, uint64_t sw, uint64_t sh,
                            uint64_t sf, uint64_t dw, uint64_t dh, uint64_t df, uint64_t *address)
{
    SwsInternal *c = swc_internal(ctx);
    c->cascaded_context[index] = alloc_set_opts(sw, sh, sf, dw, dh, df, c->opts.flags,
                                               c->opts.scaler_params);
    *address = (uintptr_t)c->cascaded_context[index];
    return true;
}

bool ff_vive_swc_stage_alpha(uint64_t ctx, uint64_t stage)
{
    swc_public(stage)->alpha_blend = swc_public(ctx)->alpha_blend; return true;
}

bool ff_vive_swc_stage_ranges(uint64_t ctx, uint64_t a, uint64_t b)
{
    swc_public(ctx)->src_range = (int)a; swc_public(ctx)->dst_range = (int)b; return true;
}

bool ff_vive_swc_init_stage(uint64_t stage, uint64_t *code)
{
    *code = (uint32_t)sws_init_context(swc_public(stage), NULL, NULL); return true;
}

bool ff_vive_swc_yuv_to_rgb(uint64_t ctx, uint64_t request, uint64_t sr,
                            uint64_t bright, uint64_t contrast, uint64_t sat)
{
    SwsInternal *c = swc_internal(ctx);
    const SwcMatrices *m = (const SwcMatrices *)(uintptr_t)request;
    ff_yuv2rgb_c_init_tables(c, m->in, sr, bright, contrast, sat);
#if ARCH_PPC
    ff_yuv2rgb_init_tables_ppc(c, m->in, bright, contrast, sat);
#endif
    return true;
}

bool ff_vive_swc_rgb_to_yuv(uint64_t ctx, uint64_t request, uint64_t dr)
{
    const SwcMatrices *m = (const SwcMatrices *)(uintptr_t)request;
    fill_rgb2yuv_table(swc_internal(ctx), m->out, dr); return true;
}

bool ff_vive_swc_expose_tables(uint64_t ctx, uint64_t reply)
{
    SwsInternal *c = swc_internal(ctx);
    SwcReply *r = (SwcReply *)(uintptr_t)reply;
    *r->in = c->srcColorspaceTable;
    *r->out = c->dstColorspaceTable;
    return true;
}

bool ff_vive_swc_read_range(uint64_t ctx, uint64_t side, uint64_t *yuv, uint64_t *stored)
{
    SwsContext *s = swc_public(ctx);
    *yuv = !range_override_needed(side ? s->dst_format : s->src_format);
    *stored = (uint32_t)(side ? s->dst_range : s->src_range);
    return true;
}

bool ff_vive_swc_put_range(uint64_t reply, uint64_t side, uint64_t value)
{
    SwcReply *r = (SwcReply *)(uintptr_t)reply;
    *(side ? r->dr : r->sr) = (int)value;
    return true;
}

bool ff_vive_swc_expose_adjustments(uint64_t ctx, uint64_t reply)
{
    SwsInternal *c = swc_internal(ctx);
    SwcReply *r = (SwcReply *)(uintptr_t)reply;
    *r->b = c->brightness; *r->c = c->contrast; *r->s = c->saturation;
    return true;
}

static int swc_set(SwsContext *s, const int inv[4], int sr, const int out[4], int dr,
                   int brightness, int contrast, int saturation)
{
    SwcMatrices m = {inv, out};
    uint64_t code;
    av_assert0(vive_swc_set_colors((uintptr_t)s, (uintptr_t)&m, (uint32_t)sr, (uint32_t)dr,
                                   (uint32_t)brightness, (uint32_t)contrast,
                                   (uint32_t)saturation, &code));
    return (int)code;
}

static int swc_get(SwsContext *s, int **inv, int *sr, int **out, int *dr,
                   int *brightness, int *contrast, int *saturation)
{
    SwcReply r = {inv, out, sr, dr, brightness, contrast, saturation};
    uint64_t code;
    av_assert0(vive_swc_details((uintptr_t)s, (uintptr_t)&r, &code));
    return (int)code;
}
