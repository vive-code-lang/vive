/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveGraphPortable {
    SwsContext *ctx;
    SwsOpList rest;
    int count;
    SwsPixelType type;
    SwsCompiledOp *out;
    SwsOpChain *chain;
} ViveGraphPortable;

bool ff_vive_sws_graph_new_chain(uint64_t state, uint64_t *got)
{
    ViveGraphPortable *s = (void *)(uintptr_t)state;
    *got = (s->chain = ff_sws_op_chain_alloc()) != NULL;
    return true;
}

bool ff_vive_sws_graph_chain_step(uint64_t state, uint64_t *rc)
{
    ViveGraphPortable *s = (void *)(uintptr_t)state;
    *rc = (int64_t)ff_sws_op_compile_tables(tables, FF_ARRAY_ELEMS(tables), &s->rest, SWS_BLOCK_SIZE, s->chain);
    return true;
}

bool ff_vive_sws_graph_abort_chain(uint64_t state)
{
    ViveGraphPortable *s = (void *)(uintptr_t)state;
    ff_sws_op_chain_free(s->chain);
    if (s->rest.num_ops < s->count) {
        av_log(s->ctx, AV_LOG_TRACE, "Uncompiled remainder:\n");
        ff_sws_op_list_print(s->ctx, AV_LOG_TRACE, AV_LOG_TRACE, &s->rest);
    }
    return true;
}

bool ff_vive_sws_graph_finish_chain(uint64_t state)
{
    ViveGraphPortable *s = (void *)(uintptr_t)state;
    static const SwsOpFunc funcs[] = {
        [SWS_PIXEL_U8] = process_u8, [SWS_PIXEL_U16] = process_u16,
        [SWS_PIXEL_U32] = process_u32, [SWS_PIXEL_F32] = process_f32,
    };
    *s->out = (SwsCompiledOp){.slice_align = 1, .block_size = SWS_BLOCK_SIZE,
                              .cpu_flags = s->chain->cpu_flags, .priv = s->chain,
                              .free = ff_sws_op_chain_free_cb, .func = funcs[s->type]};
    return true;
}
