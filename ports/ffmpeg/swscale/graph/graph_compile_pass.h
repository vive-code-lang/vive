/* SPDX-License-Identifier: LGPL-2.1-or-later */
#if CONFIG_LIBVIVE_SWSCALE_GRAPH_VULKAN && CONFIG_VULKAN && CONFIG_UNSTABLE
#include <vk_graph_copy.h>
#endif
typedef struct ViveGraphCompilePass {
    SwsGraph *graph;
    SwsOpList *ops;
    const SwsFormat *dst;
    SwsPass *input, **out;
    SwsOpPass *p;
} ViveGraphCompilePass;

bool ff_vive_sws_graph_alias_input(uint64_t state, uint64_t *rc)
{
    ViveGraphCompilePass *s = (void *)(uintptr_t)state;
#if CONFIG_LIBVIVE_SWSCALE_GRAPH_VULKAN && CONFIG_VULKAN && CONFIG_UNSTABLE
    if (s->ops->src.hw_format == AV_PIX_FMT_VULKAN) {
        *rc = (int64_t)ff_vive_sws_vk_copy_pass(s->graph, s->dst, s->ops, s->input, s->out);
        return true;
    }
#endif
    *s->out = s->input; *rc = 0;
    return true;
}

bool ff_vive_sws_graph_missing_io(uint64_t state)
{
    ViveGraphCompilePass *s = (void *)(uintptr_t)state;
    av_log(s->graph->ctx, AV_LOG_ERROR, "First and last operations must be a read and write, respectively.\n");
    return true;
}

bool ff_vive_sws_graph_rewrite_pass(uint64_t state, uint64_t *rc)
{
    ViveGraphCompilePass *s = (void *)(uintptr_t)state;
    *rc = (int64_t)ff_sws_op_list_optimize(s->ops);
    return true;
}

bool ff_vive_sws_graph_analyze_pass(uint64_t state)
{
    ff_sws_op_list_update_comps(((ViveGraphCompilePass *)(uintptr_t)state)->ops);
    return true;
}

bool ff_vive_sws_graph_alloc_op_pass(uint64_t state, uint64_t *ok)
{
    ViveGraphCompilePass *s = (void *)(uintptr_t)state;
    *ok = (s->p = av_mallocz(sizeof(*s->p))) != NULL;
    return true;
}

bool ff_vive_sws_graph_compile_op_pass(uint64_t state, uint64_t *rc)
{
    ViveGraphCompilePass *s = (void *)(uintptr_t)state;
    *rc = (int64_t)ff_sws_ops_compile(s->graph->ctx, s->ops, &s->p->comp);
    return true;
}

static inline void vive_graph_describe_io(const SwsOp *op, int block, int *planes, int *bits, int *bytes)
{
    uint64_t count, depth, span;
    av_assert0(vive_sws_graph_rwshape(op->rw.elems, op->rw.packed, op->rw.frac,
                                     ff_sws_pixel_type_size(op->type), block, &count, &depth, &span));
    *planes = count; *bits = depth; *bytes = span;
}

bool ff_vive_sws_graph_bind_sides(uint64_t state)
{
    ViveGraphCompilePass *s = (void *)(uintptr_t)state;
    SwsOpPass *p = s->p;
    SwsOpExec *e = &p->exec_base;
    const SwsOpList *ops = s->ops;
    e->width = s->dst->width; e->height = s->dst->height;
    vive_graph_describe_io(ff_sws_op_list_input(ops), p->comp.block_size,
                          &p->planes_in, &p->pixel_bits_in, &e->block_size_in);
    vive_graph_describe_io(ff_sws_op_list_output(ops), p->comp.block_size,
                          &p->planes_out, &p->pixel_bits_out, &e->block_size_out);
    for (int i = 0; i < 4; i++) {
        p->idx_in[i] = i < p->planes_in ? ops->order_src.in[i] : -1;
        p->idx_out[i] = i < p->planes_out ? ops->order_dst.in[i] : -1;
    }
    return true;
}

bool ff_vive_sws_graph_attach_op_pass(uint64_t state, uint64_t *rc)
{
    ViveGraphCompilePass *s = (void *)(uintptr_t)state;
    const SwsFormat *d = s->dst;
    SwsOpPass *p = s->p;
    int ret = ff_sws_graph_add_pass(s->graph, d->format, d->width, d->height, s->input,
                                    p->comp.slice_align, p, op_pass_run, s->out);
    if (!ret) { (*s->out)->setup = op_pass_setup; (*s->out)->free = op_pass_free; }
    *rc = (int64_t)ret;
    return true;
}

bool ff_vive_sws_graph_close_op_pass(uint64_t state)
{
    op_pass_free(((ViveGraphCompilePass *)(uintptr_t)state)->p);
    return true;
}
