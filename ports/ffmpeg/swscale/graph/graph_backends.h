/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_graph.h>

typedef struct ViveGraphBackend {
    SwsContext *ctx;
    const SwsOpList *ops;
    SwsCompiledOp *out;
    const SwsOpBackend *backend;
    SwsCompiledOp compiled;
    SwsOpList *copy;
} ViveGraphBackend;

bool ff_vive_sws_graph_new_copy(uint64_t state, uint64_t *exists)
{
    ViveGraphBackend *s = (void *)(uintptr_t)state;
    *exists = (s->copy = ff_sws_op_list_duplicate(s->ops)) != NULL;
    return true;
}

bool ff_vive_sws_graph_analyze_copy(uint64_t state)
{
    ff_sws_op_list_update_comps(((ViveGraphBackend *)(uintptr_t)state)->copy);
    return true;
}

bool ff_vive_sws_graph_choose_kernel(uint64_t state, uint64_t *rc)
{
    ViveGraphBackend *s = (void *)(uintptr_t)state;
    *rc = (int64_t)s->backend->compile(s->ctx, s->copy, &s->compiled);
    return true;
}

bool ff_vive_sws_graph_use_kernel(uint64_t state)
{
    ViveGraphBackend *s = (void *)(uintptr_t)state;
    *s->out = s->compiled;
    return true;
}

bool ff_vive_sws_graph_failed_kernel(uint64_t state, uint64_t status)
{
    const ViveGraphBackend *s = (const void *)(uintptr_t)state;
    int rc = (int64_t)status;
    av_log(s->ctx, rc == AVERROR(ENOTSUP) ? AV_LOG_TRACE : AV_LOG_ERROR,
           "Backend '%s' failed to compile operations: %s\n", s->backend->name, av_err2str(rc));
    return true;
}

bool ff_vive_sws_graph_close_copy(uint64_t state)
{
    ff_sws_op_list_free(&((ViveGraphBackend *)(uintptr_t)state)->copy);
    return true;
}

bool ff_vive_sws_graph_backend_format(uint64_t state, uint64_t i, uint64_t *exists, uint64_t *format)
{
    const SwsOpBackend *b = ff_sws_op_backends[i];
    *exists = b != NULL;
    *format = b ? (int64_t)b->hw_format : 0;
    return true;
}

bool ff_vive_sws_graph_try_backend(uint64_t state, uint64_t i, uint64_t *rc)
{
    const ViveGraphBackend *s = (const void *)(uintptr_t)state;
    *rc = (int64_t)ff_sws_ops_compile_backend(s->ctx, ff_sws_op_backends[i], s->ops, s->out);
    return true;
}

bool ff_vive_sws_graph_selected_backend(uint64_t state, uint64_t i)
{
    const ViveGraphBackend *s = (const void *)(uintptr_t)state;
    av_log(s->ctx, AV_LOG_VERBOSE, "Compiled using backend '%s': "
           "block size = %d, over-read = %d, over-write = %d, cpu flags = 0x%x\n",
           ff_sws_op_backends[i]->name, s->out->block_size, s->out->over_read, s->out->over_write, s->out->cpu_flags);
    return true;
}

bool ff_vive_sws_graph_missing_backend(uint64_t state)
{
    const ViveGraphBackend *s = (const void *)(uintptr_t)state;
    av_log(s->ctx, AV_LOG_WARNING, "No backend found for operations:\n");
    ff_sws_op_list_print(s->ctx, AV_LOG_WARNING, AV_LOG_TRACE, s->ops);
    return true;
}
