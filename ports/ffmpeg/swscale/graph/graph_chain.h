/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_graph.h>
#include "libavutil/intreadwrite.h"

typedef struct ViveGraphTables {
    const SwsOpTable *const *tables;
    const SwsOp *op;
    const SwsComps *next;
    SwsOpList *list;
    SwsOpChain *chain;
    SwsOpPriv priv;
    const SwsOpEntry **selected;
} ViveGraphTables;

static unsigned vive_graph_unused(const bool lanes[4])
{
    return lanes[0] | lanes[1] << 1 | lanes[2] << 2 | lanes[3] << 3;
}

static uint64_t vive_graph_rw(SwsReadWriteOp rw)
{
    return rw.elems | rw.frac << 8 | rw.packed << 16;
}

static uint64_t vive_graph_q(AVRational q)
{
    return (uint32_t)q.num | ((uint64_t)(uint32_t)q.den << 32);
}

bool ff_vive_sws_graph_table(uint64_t state, uint64_t index, uint64_t *block, uint64_t *flags)
{
    const ViveGraphTables *v = (const void *)(uintptr_t)state;
    *block = v->tables[index]->block_size;
    *flags = v->tables[index]->cpu_flags;
    return true;
}

bool ff_vive_sws_graph_entry(uint64_t state, uint64_t table, uint64_t i, uint64_t *pointer, uint64_t *score)
{
    const ViveGraphTables *v = (const void *)(uintptr_t)state;
    const SwsOpEntry *e = v->tables[table]->entries[i];
    const SwsOp *op = v->op;
    *pointer = (uintptr_t)e;
    *score = 0;
    if (!e || e->op != op->op) return true;
    uint64_t a = 0, b = 0;
    const uint8_t *constants = NULL;
    if (op->op == SWS_OP_CLEAR) constants = (const uint8_t *)op->c.q4;
    if (!e->flexible) {
      switch (op->op) {
    case SWS_OP_READ: case SWS_OP_WRITE:
        a = vive_graph_rw(op->rw); b = vive_graph_rw(e->rw); break;
    case SWS_OP_PACK: case SWS_OP_UNPACK:
        a = AV_RL32(op->pack.pattern); b = AV_RL32(e->pack.pattern); break;
    case SWS_OP_SWIZZLE:
        a = AV_RL32(op->swizzle.in); b = AV_RL32(e->swizzle.in); break;
    case SWS_OP_CONVERT:
        a = op->convert.to | (op->convert.expand << 8);
        b = e->convert.to | (e->convert.expand << 8); break;
    case SWS_OP_SCALE: a = vive_graph_q(op->c.q); b = vive_graph_q(e->scale); break;
    case SWS_OP_CLEAR: b = (uint32_t)e->clear_value; break;
    case SWS_OP_DITHER: a = op->dither.size_log2; b = e->dither_size; break;
    case SWS_OP_LINEAR: a = op->lin.mask; b = e->linear_mask; break;
      default: break;
      }
    }
    return vive_sws_graph_match(constants, constants ? sizeof(op->c.q4) : 0,
        op->op, op->type, e->type, ff_sws_pixel_type_size(op->type), ff_sws_pixel_type_size(e->type),
        vive_graph_unused(op->comps.unused), vive_graph_unused(e->unused), vive_graph_unused(v->next->unused),
        e->flexible, a, b, AV_HAVE_BIGENDIAN, score);
}

bool ff_vive_sws_graph_setup_entry(uint64_t state, uint64_t entry, uint64_t *rc)
{
    ViveGraphTables *s = (void *)(uintptr_t)state;
    const SwsOpEntry *e = (const void *)(uintptr_t)entry;
    *rc = e->setup ? (int64_t)e->setup(s->op, &s->priv) : 0;
    return true;
}

bool ff_vive_sws_graph_append_entry(uint64_t state, uint64_t entry, uint64_t flags, uint64_t *rc)
{
    ViveGraphTables *s = (void *)(uintptr_t)state;
    const SwsOpEntry *e = (const void *)(uintptr_t)entry;
    s->chain->cpu_flags |= flags;
    *rc = (int64_t)ff_sws_op_chain_append(s->chain, e->func, e->free, &s->priv);
    if (!*rc && s->selected) *s->selected = e;
    return true;
}

bool ff_vive_sws_graph_drop_entry(uint64_t state, uint64_t entry)
{
    ViveGraphTables *s = (void *)(uintptr_t)state;
    const SwsOpEntry *e = (const void *)(uintptr_t)entry;
    if (e->free) e->free(s->priv.ptr);
    return true;
}

bool ff_vive_sws_graph_advance_op(uint64_t state, uint64_t *remaining)
{
    SwsOpList *s = ((ViveGraphTables *)(uintptr_t)state)->list;
    s->ops++;
    *remaining = --s->num_ops;
    return true;
}

typedef struct ViveGraphAppend {
    SwsOpChain *chain;
    SwsFuncPtr func;
    void (*free)(void *);
    const SwsOpPriv *priv;
} ViveGraphAppend;

bool ff_vive_sws_graph_store_kernel(uint64_t state, uint64_t index, uint64_t next)
{
    ViveGraphAppend *s = (void *)(uintptr_t)state;
    s->chain->impl[index].cont = s->func;
    s->chain->impl[next].priv = *s->priv;
    s->chain->free[next] = s->free;
    s->chain->num_impl = next;
    return true;
}

bool ff_vive_sws_graph_drop_kernel(uint64_t chain, uint64_t i)
{
    SwsOpChain *s = (void *)(uintptr_t)chain;
    if (s->free[i]) s->free[i](s->impl[i].priv.ptr);
    return true;
}

bool ff_vive_sws_graph_free_chain(uint64_t chain)
{
    av_free((void *)(uintptr_t)chain);
    return true;
}

int ff_vive_sws_compile_table_entry(const SwsOpTable *const tables[], int num_tables, SwsOpList *ops,
                                    int block_size, SwsOpChain *chain, const SwsOpEntry **selected);

int ff_vive_sws_compile_table_entry(const SwsOpTable *const tables[], int num_tables, SwsOpList *ops,
                                    int block_size, SwsOpChain *chain, const SwsOpEntry **selected)
{
    static const SwsOp dummy = {.comps.unused = {true, true, true, true}};
    const SwsOp *next = ops->num_ops > 1 ? &ops->ops[1] : &dummy;
    ViveGraphTables state = {.tables = tables, .op = ops->ops, .next = &next->comps,
                             .list = ops, .chain = chain, .selected = selected};
    uint64_t status;
    av_assert0(vive_sws_graph_compile_tables((uintptr_t)&state, num_tables, block_size, av_get_cpu_flags(),
                                             AVERROR(ENOTSUP), AVERROR(EAGAIN), &status));
    return (int)(int64_t)status;
}
