/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveGraphRows {
    const SwsOpExec *exec;
    const SwsOpImpl *impl;
    void (*enter)(SwsOpIter *, const SwsOpImpl *, u32block_t [4]);
    SwsOpIter iter;
    u32block_t reg[4];
} ViveGraphRows;

bool ff_vive_sws_graph_begin_row(uint64_t state, uint64_t y, uint64_t offset)
{
    ViveGraphRows *r = (void *)(uintptr_t)state;
    r->iter.y = y;
    for (int i = 0; i < 4; i++) {
        const uint8_t *in = r->exec->in[i];
        uint8_t *out = r->exec->out[i];
        r->iter.in[i] = in ? in + (ptrdiff_t)offset * r->exec->in_stride[i] : NULL;
        r->iter.out[i] = out ? out + (ptrdiff_t)offset * r->exec->out_stride[i] : NULL;
    }
    return true;
}

bool ff_vive_sws_graph_enter_block(uint64_t state, uint64_t x)
{
    ViveGraphRows *r = (void *)(uintptr_t)state;
    r->iter.x = x;
    r->enter(&r->iter, r->impl, r->reg);
    return true;
}
