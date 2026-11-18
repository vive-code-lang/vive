/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveGraphConvert {
    SwsGraph *graph;
    const SwsFormat *src, *dst;
    SwsPass *input, **output;
    SwsOpList *ops;
} ViveGraphConvert;

bool ff_vive_sws_graph_create_ops(uint64_t state, uint64_t *rc)
{
    ViveGraphConvert *s = (void *)(uintptr_t)state;
    s->ops = ff_sws_op_list_alloc();
    if (s->ops) {
        s->ops->src = *s->src;
        s->ops->dst = *s->dst;
    }
    *rc = s->ops ? 0 : AVERROR(ENOMEM);
    return true;
}

#define VIVE_CONVERT_BIND(name, expr) \
bool ff_vive_sws_graph_ ## name(uint64_t state, uint64_t *rc) { \
    ViveGraphConvert *s = (void *)(uintptr_t)state; *rc = (int64_t)(expr); return true; \
}

VIVE_CONVERT_BIND(read_format, ff_sws_decode_pixfmt(s->ops, s->src->format))
VIVE_CONVERT_BIND(read_color, ff_sws_decode_colors(s->graph->ctx, SWS_PIXEL_F32, s->ops, s->src, &s->graph->incomplete))
VIVE_CONVERT_BIND(write_color, ff_sws_encode_colors(s->graph->ctx, SWS_PIXEL_F32, s->ops, s->src, s->dst, &s->graph->incomplete))
VIVE_CONVERT_BIND(write_format, ff_sws_encode_pixfmt(s->ops, s->dst->format))
VIVE_CONVERT_BIND(compile_ops, ff_sws_compile_pass(s->graph, s->ops, 0, s->dst, s->input, s->output))
VIVE_CONVERT_BIND(convert_legacy, add_legacy_sws_pass(s->graph, s->src, s->dst, s->input, s->output))

bool ff_vive_sws_graph_optimize_ops(uint64_t state, uint64_t *rc)
{
    ViveGraphConvert *s = (void *)(uintptr_t)state;
    SwsContext *ctx = s->graph->ctx;
    av_log(ctx, AV_LOG_VERBOSE, "Conversion pass for %s -> %s:\n",
           av_get_pix_fmt_name(s->src->format), av_get_pix_fmt_name(s->dst->format));
    av_log(ctx, AV_LOG_DEBUG, "Unoptimized operation list:\n");
    ff_sws_op_list_print(ctx, AV_LOG_DEBUG, AV_LOG_TRACE, s->ops);
    *rc = (int64_t)ff_sws_op_list_optimize(s->ops);
    av_log(ctx, AV_LOG_DEBUG, "Optimized operation list:\n");
    ff_sws_op_list_print(ctx, AV_LOG_VERBOSE, AV_LOG_TRACE, s->ops);
    return true;
}

bool ff_vive_sws_graph_free_ops(uint64_t state)
{
    ViveGraphConvert *s = (void *)(uintptr_t)state;
    ff_sws_op_list_free(&s->ops);
    return true;
}
#undef VIVE_CONVERT_BIND
