/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveGraphResampler {
    SwsGraph *graph;
    SwsContext *ctx;
    SwsInternal *c;
    SwsPass *pass;
} ViveGraphResampler;

static int init_legacy_subpass(SwsGraph *, SwsContext *, SwsPass *, SwsPass **);

bool ff_vive_sws_graph_take_cascade(uint64_t state, uint64_t i, uint64_t *rc)
{
    ViveGraphResampler *r = (void *)(uintptr_t)state;
    SwsContext *sub = r->c->cascaded_context[i];
    r->c->cascaded_context[i] = NULL;
    *rc = (int64_t)init_legacy_subpass(r->graph, sub, r->pass, &r->pass);
    return true;
}

bool ff_vive_sws_graph_free_parent(uint64_t state)
{
    sws_free_context(&((ViveGraphResampler *)(uintptr_t)state)->ctx);
    return true;
}

#define VIVE_RESAMPLE_STAGE(name, format, w, h, run) \
bool ff_vive_sws_graph_ ## name(uint64_t state, uint64_t *rc) { \
    ViveGraphResampler *r = (void *)(uintptr_t)state; \
    *rc = (int64_t)ff_sws_graph_add_pass(r->graph, format, r->ctx->w, r->ctx->h, r->pass, 1, r->c, run, &r->pass); \
    return true; \
}
VIVE_RESAMPLE_STAGE(prepare_alpha, AV_PIX_FMT_RGBA, src_w, src_h, run_rgb0)
VIVE_RESAMPLE_STAGE(decode_xyz, AV_PIX_FMT_RGB48, src_w, src_h, run_xyz2rgb)
VIVE_RESAMPLE_STAGE(encode_xyz, AV_PIX_FMT_RGB48, dst_w, dst_h, run_rgb2xyz)
#undef VIVE_RESAMPLE_STAGE

bool ff_vive_sws_graph_set_resampler(uint64_t state, uint64_t align, uint64_t *rc, uint64_t *slices)
{
    ViveGraphResampler *r = (void *)(uintptr_t)state;
    int ret = ff_sws_graph_add_pass(r->graph, r->ctx->dst_format, r->ctx->dst_w, r->ctx->dst_h,
                                    r->pass, align, r->ctx, r->c->convert_unscaled ? run_legacy_unscaled : run_legacy_swscale,
                                    &r->pass);
    *slices = 0;
    if (!ret) {
        r->pass->setup = setup_legacy_swscale; r->pass->free = free_legacy_swscale;
        *slices = r->pass->num_slices;
    }
    *rc = (int64_t)ret;
    return true;
}

bool ff_vive_sws_graph_allocate_slices(uint64_t state, uint64_t n, uint64_t *got)
{
    SwsInternal *c = ((ViveGraphResampler *)(uintptr_t)state)->c;
    *got = (c->slice_ctx = av_calloc(n, sizeof(*c->slice_ctx))) != NULL;
    return true;
}

bool ff_vive_sws_graph_new_slice(uint64_t state, uint64_t i, uint64_t *got)
{
    ViveGraphResampler *r = (void *)(uintptr_t)state;
    SwsContext *sub = r->c->slice_ctx[i] = sws_alloc_context();
    if (sub) { r->c->nb_slice_ctx++; sws_internal(sub)->parent = r->ctx; }
    *got = sub != NULL;
    return true;
}

bool ff_vive_sws_graph_clone_options(uint64_t state, uint64_t i, uint64_t *rc)
{
    const ViveGraphResampler *r = (const void *)(uintptr_t)state;
    *rc = (int64_t)av_opt_copy(r->c->slice_ctx[i], r->ctx);
    return true;
}

bool ff_vive_sws_graph_initialize_slice(uint64_t state, uint64_t i, uint64_t *rc)
{
    const SwsInternal *c = ((const ViveGraphResampler *)(uintptr_t)state)->c;
    *rc = (int64_t)ff_sws_init_single_context(c->slice_ctx[i], NULL, NULL);
    return true;
}

bool ff_vive_sws_graph_bind_colorspace(uint64_t state, uint64_t i)
{
    const SwsInternal *c = ((const ViveGraphResampler *)(uintptr_t)state)->c;
    SwsContext *s = c->slice_ctx[i];
    SwsInternal *child = sws_internal(s);
    sws_setColorspaceDetails(s, c->srcColorspaceTable, s->src_range, c->dstColorspaceTable,
                             s->dst_range, c->brightness, c->contrast, c->saturation);
    memcpy(child->srcColorspaceTable, c->srcColorspaceTable, sizeof(c->srcColorspaceTable));
    memcpy(child->dstColorspaceTable, c->dstColorspaceTable, sizeof(c->dstColorspaceTable));
    return true;
}

typedef struct ViveGraphLegacy {
    SwsGraph *graph;
    const SwsFormat *src, *dst;
    SwsContext *ctx;
    SwsPass *input, **output;
} ViveGraphLegacy;

bool ff_vive_sws_graph_new_resampler(uint64_t state, uint64_t src_full, uint64_t dst_full, uint64_t *got)
{
    ViveGraphLegacy *r = (void *)(uintptr_t)state;
    SwsContext *s = r->ctx = sws_alloc_context(), *parent = r->graph->ctx;
    *got = s != NULL;
    if (s) {
        s->flags = parent->flags; s->dither = parent->dither;
        s->alpha_blend = parent->alpha_blend; s->gamma_flag = parent->gamma_flag;
        s->src_w = r->src->width; s->src_h = r->src->height; s->src_format = r->src->format; s->src_range = src_full;
        s->dst_w = r->dst->width; s->dst_h = r->dst->height; s->dst_format = r->dst->format; s->dst_range = dst_full;
        get_chroma_pos(r->graph, &s->src_h_chr_pos, &s->src_v_chr_pos, r->src);
        get_chroma_pos(r->graph, &s->dst_h_chr_pos, &s->dst_v_chr_pos, r->dst);
        memcpy(s->scaler_params, parent->scaler_params, sizeof(s->scaler_params));
    }
    return true;
}

bool ff_vive_sws_graph_mark_incomplete(uint64_t state)
{
    ((ViveGraphLegacy *)(uintptr_t)state)->graph->incomplete = 1;
    return true;
}

static int *vive_graph_chroma_option(SwsContext *c, unsigned i)
{
    int *p[] = { &c->src_h_chr_pos, &c->src_v_chr_pos, &c->dst_h_chr_pos, &c->dst_v_chr_pos };
    return p[i];
}

bool ff_vive_sws_graph_chroma_options(uint64_t state, uint64_t i, uint64_t *current, uint64_t *override)
{
    const ViveGraphLegacy *r = (const void *)(uintptr_t)state;
    *current = (int64_t)*vive_graph_chroma_option(r->ctx, i);
    *override = (int64_t)*vive_graph_chroma_option(r->graph->ctx, i);
    return true;
}

bool ff_vive_sws_graph_assign_chroma(uint64_t state, uint64_t i, uint64_t value)
{
    const ViveGraphLegacy *r = (const void *)(uintptr_t)state;
    *vive_graph_chroma_option(r->ctx, i) = (int64_t)value;
    return true;
}

bool ff_vive_sws_graph_warn_chroma(uint64_t state)
{
    av_log(NULL, AV_LOG_WARNING, "Setting chroma position directly is deprecated, make sure "
           "the frame is tagged with the correct chroma location.\n");
    return true;
}

bool ff_vive_sws_graph_initialize_resampler(uint64_t state, uint64_t *rc)
{
    const ViveGraphLegacy *r = (const void *)(uintptr_t)state;
    *rc = (int64_t)sws_init_context(r->ctx, NULL, NULL);
    return true;
}

bool ff_vive_sws_graph_close_resampler(uint64_t state)
{
    sws_free_context(&((ViveGraphLegacy *)(uintptr_t)state)->ctx);
    return true;
}

bool ff_vive_sws_graph_set_colorspace(uint64_t state)
{
    const ViveGraphLegacy *r = (const void *)(uintptr_t)state;
    int in_full, out_full, brightness, contrast, saturation;
    int *inv, *table;
    sws_getColorspaceDetails(r->ctx, &inv, &in_full, &table, &out_full, &brightness, &contrast, &saturation);
    sws_setColorspaceDetails(r->ctx, sws_getCoefficients(r->src->csp), in_full,
                             sws_getCoefficients(r->dst->csp), out_full, brightness, contrast, saturation);
    return true;
}

bool ff_vive_sws_graph_own_resampler(uint64_t state, uint64_t *rc)
{
    ViveGraphLegacy *r = (void *)(uintptr_t)state;
    *rc = (int64_t)init_legacy_subpass(r->graph, r->ctx, r->input, r->output);
    return true;
}
