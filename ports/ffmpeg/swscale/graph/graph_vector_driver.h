/* SPDX-License-Identifier: LGPL-2.1-or-later */
int ff_vive_sws_compile_table_entry(const SwsOpTable *const [], int, SwsOpList *, int, SwsOpChain *,
                                    const SwsOpEntry **);

typedef struct ViveGraphVector {
    SwsContext *ctx;
    SwsOpList rest;
    int count;
    SwsCompiledOp *out;
    SwsOpChain *chain;
    ViveGraphVectorCode *code;
} ViveGraphVector;

bool ff_vive_sws_graph_fast_shuffle(uint64_t state, uint64_t wide, uint64_t *rc)
{
    ViveGraphVector *s = (void *)(uintptr_t)state;
    *rc = (int64_t)solve_shuffle(&s->rest, wide, s->out);
    return true;
}

bool ff_vive_sws_graph_vector_shape(uint64_t state, uint64_t *largest, uint64_t *src,
                                    uint64_t *packed, uint64_t *in_frac, uint64_t *dst, uint64_t *interleaved, uint64_t *out_frac)
{
    ViveGraphVector *s = (void *)(uintptr_t)state;
    const SwsOp *r = ff_sws_op_list_input(&s->rest), *w = ff_sws_op_list_output(&s->rest);
    *largest = ff_sws_op_list_max_size(&s->rest);
    *src = r ? r->rw.elems : 0; *packed = r && r->rw.packed; *in_frac = r ? r->rw.frac : 0;
    *dst = w->rw.elems; *interleaved = w->rw.packed; *out_frac = w->rw.frac;
    return true;
}

bool ff_vive_sws_graph_begin_vector(uint64_t state, uint64_t block, uint64_t read, uint64_t write, uint64_t *got)
{
    ViveGraphVector *s = (void *)(uintptr_t)state;
    s->chain = ff_sws_op_chain_alloc();
    if (s->chain) {
        s->code = vive_graph_vector_alloc(s->count, s->chain);
        if (!s->code) ff_sws_op_chain_free(s->chain);
    }
    *got = s->code != NULL;
    if (*got) {
        s->code->pixels = block;
        *s->out = (SwsCompiledOp){.priv = s->code, .slice_align = 1, .free = vive_graph_vector_free,
                                  .block_size = block, .over_read = read, .over_write = write};
    }
    return true;
}

bool ff_vive_sws_graph_vector_op(uint64_t state, uint64_t *op, uint64_t *elems, uint64_t *packed,
                                 uint64_t *frac, uint64_t *unit)
{
    const SwsOp *x = ((const ViveGraphVector *)(uintptr_t)state)->rest.ops;
    *op = x->op; *unit = ff_sws_pixel_type_size(x->type);
    if (x->op == SWS_OP_READ || x->op == SWS_OP_WRITE) {
        *elems = x->rw.elems; *packed = x->rw.packed; *frac = x->rw.frac;
    } else { *elems = 0; *packed = 0; *frac = 0; }
    return true;
}

bool ff_vive_sws_graph_bind_vector(uint64_t state, uint64_t block, uint64_t invariant, uint64_t *rc)
{
    ViveGraphVector *s = (void *)(uintptr_t)state;
    SwsOp *op = s->rest.ops;
    const SwsOp original = *op;
    if (invariant) {
        if (op->op == SWS_OP_CLEAR) normalize_clear(op);
        op->type = SWS_PIXEL_U8;
    }
    const SwsOpEntry *selected = NULL;
    int ret = ff_vive_sws_compile_table_entry(tables, FF_ARRAY_ELEMS(tables), &s->rest, block, s->chain, &selected);
    if (ret == 0 || ret == AVERROR(EAGAIN)) {
        int result = vive_graph_vector_record(s->code, &original, selected, &s->chain->impl[s->chain->num_impl].priv);
        if (result < 0) ret = result;
    }
    *rc = (int64_t)ret;
    return true;
}

bool ff_vive_sws_graph_end_vector(uint64_t state, uint64_t planes, uint64_t *rc)
{
    ViveGraphVector *s = (void *)(uintptr_t)state;
    int ret = ff_sws_op_chain_append(s->chain, NULL, NULL, &(SwsOpPriv){0});
    if (!ret) { s->out->func = vive_graph_vector_run; s->out->cpu_flags = s->chain->cpu_flags; }
    *rc = (int64_t)ret;
    return true;
}

bool ff_vive_sws_graph_discard_vector(uint64_t state, uint64_t report)
{
    ViveGraphVector *s = (void *)(uintptr_t)state;
    vive_graph_vector_free(s->code);
    if (report && s->rest.num_ops < s->count) {
        av_log(s->ctx, AV_LOG_TRACE, "Uncompiled remainder:\n");
        ff_sws_op_list_print(s->ctx, AV_LOG_TRACE, AV_LOG_TRACE, &s->rest);
    }
    return true;
}
