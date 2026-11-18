/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveGraphRequest {
    SwsContext *ctx;
    const SwsFormat *dst, *src;
    int field;
    SwsGraph **out;
} ViveGraphRequest;

bool ff_vive_sws_graph_allocate(uint64_t state, uint64_t *out)
{
    const ViveGraphRequest *r = (const void *)(uintptr_t)state;
    SwsGraph *g = av_mallocz(sizeof(*g));
    if (g) { g->ctx = r->ctx; g->opts_copy = *r->ctx; g->src = *r->src; g->dst = *r->dst; g->field = r->field; }
    *out = (uintptr_t)g;
    return true;
}

bool ff_vive_sws_graph_start_threads(uint64_t graph, uint64_t wanted, uint64_t *rc)
{
    SwsGraph *g = (void *)(uintptr_t)graph;
    *rc = (int64_t)avpriv_slicethread_create(&g->slicethread, g, sws_graph_worker, NULL, wanted);
    return true;
}

bool ff_vive_sws_graph_assign_threads(uint64_t graph, uint64_t n)
{
    ((SwsGraph *)(uintptr_t)graph)->num_threads = n;
    return true;
}

bool ff_vive_sws_graph_init_passes(uint64_t graph, uint64_t *rc)
{
    *rc = (int64_t)init_passes((void *)(uintptr_t)graph);
    return true;
}

bool ff_vive_sws_graph_discard(uint64_t graph)
{
    SwsGraph *g = (void *)(uintptr_t)graph;
    ff_sws_graph_free(&g);
    return true;
}

bool ff_vive_sws_graph_stop_threads(uint64_t graph)
{
    SwsGraph *g = (void *)(uintptr_t)graph;
    avpriv_slicethread_free(&g->slicethread);
    return true;
}

bool ff_vive_sws_graph_release_pass(uint64_t graph, uint64_t i)
{
    const SwsGraph *g = (const void *)(uintptr_t)graph;
    SwsPass *p = g->passes[i];
    if (p->free) p->free(p->priv);
    av_refstruct_unref(&p->output);
    av_free(p);
    return true;
}

bool ff_vive_sws_graph_release_graph(uint64_t graph)
{
    SwsGraph *g = (void *)(uintptr_t)graph;
    av_frame_free(&g->staged_input);
    av_free(g->passes); av_free(g);
    return true;
}

bool ff_vive_sws_graph_same_formats(uint64_t state, uint64_t *equal)
{
    const ViveGraphRequest *r = (const void *)(uintptr_t)state;
    const SwsGraph *g = *r->out;
    *equal = ff_fmt_equal(&g->src, r->src) && ff_fmt_equal(&g->dst, r->dst);
    return true;
}

bool ff_vive_sws_graph_same_options(uint64_t state, uint64_t *equal)
{
    const ViveGraphRequest *r = (const void *)(uintptr_t)state;
#define OPTION(field) {offsetof(SwsContext, field), sizeof(((SwsContext *)0)->field)}
    static const uint32_t fields[][2] = {
        OPTION(flags), OPTION(threads), OPTION(dither), OPTION(alpha_blend), OPTION(gamma_flag),
        OPTION(src_h_chr_pos), OPTION(src_v_chr_pos), OPTION(dst_h_chr_pos), OPTION(dst_v_chr_pos),
        OPTION(intent), OPTION(scaler_params),
    };
#undef OPTION
    return vive_sws_graph_equal_options((const uint8_t *)r->ctx, sizeof(*r->ctx),
                                       (const uint8_t *)&(*r->out)->opts_copy, sizeof(*r->ctx),
                                       (const uint8_t *)fields, sizeof(fields), AV_HAVE_BIGENDIAN, equal);
}

bool ff_vive_sws_graph_metadata(uint64_t state)
{
    const ViveGraphRequest *r = (const void *)(uintptr_t)state;
    ff_sws_graph_update_metadata(*r->out, &r->src->color);
    return true;
}

bool ff_vive_sws_graph_clear_cache(uint64_t state)
{
    const ViveGraphRequest *r = (const void *)(uintptr_t)state;
    ff_sws_graph_free(r->out);
    return true;
}

bool ff_vive_sws_graph_create_cached(uint64_t state, uint64_t *rc)
{
    const ViveGraphRequest *r = (const void *)(uintptr_t)state;
    *rc = (int64_t)ff_sws_graph_create(r->ctx, r->dst, r->src, r->field, r->out);
    return true;
}
