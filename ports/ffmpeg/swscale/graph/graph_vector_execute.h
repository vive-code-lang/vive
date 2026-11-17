/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_GRAPH_VECTOR_EXECUTE_H
#define VIVE_SWS_GRAPH_VECTOR_EXECUTE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_graph_vector_execute(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                                   uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_vector_input(const uint8_t *, size_t, uint8_t *, size_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_vector_output(const uint8_t *, size_t, uint8_t *, size_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_vector_operation(const uint8_t *, size_t, const uint8_t *, size_t,
                                     uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                     uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_vector_load(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_vector_store(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_vector_kernel(uint64_t, uint64_t, uint64_t, uint64_t);
#endif

#if defined(VIVE_GRAPH_VECTOR_IMPLEMENTATION) && !defined(VIVE_SWS_GRAPH_VECTOR_EXECUTE_IMPL)
#define VIVE_SWS_GRAPH_VECTOR_EXECUTE_IMPL

/* The first two uint32 fields are the checked program's instruction header.
 * Remaining fields describe the selected table entry and point into storage
 * owned by the compiled chain, independently of the source operation list. */
typedef struct ViveGraphVectorStage {
    uint32_t tag, planes;
    SwsPixelType kind;
    unsigned active, arg, aux, value[4];
    unsigned size, elems, packed, frac;
    const uint8_t *table;
    size_t table_bytes;
} ViveGraphVectorStage;

typedef struct ViveGraphVectorCode {
    SwsOpChain *chain;
    int pixels, count;
    ViveGraphVectorStage stages[];
} ViveGraphVectorCode;

static inline ViveGraphVectorCode *vive_graph_vector_alloc(int count, SwsOpChain *chain)
{
    ViveGraphVectorCode *code = av_mallocz(sizeof(*code) + (size_t)count * sizeof(code->stages[0]));
    if (code) code->chain = chain;
    return code;
}

static inline void vive_graph_vector_free(void *priv)
{
    ViveGraphVectorCode *code = priv;
    ff_sws_op_chain_free(code->chain);
    av_free(code);
}

static inline int vive_graph_vector_record(ViveGraphVectorCode *code, const SwsOp *op,
                                           const SwsOpEntry *selected, const SwsOpPriv *priv)
{
    ViveGraphVectorStage *s = &code->stages[code->count++];
    s->kind = op->type;
    s->size = ff_sws_pixel_type_size(op->type);
    s->tag = op->op;
    for (int k = 0; k < 4; k++) {
        bool used = op->op == SWS_OP_CLEAR ? selected->unused[k] : !selected->unused[k];
        s->active |= (unsigned)used << k;
        s->value[k] = priv->u32[k];
    }
    switch (op->op) {
    case SWS_OP_READ:
    case SWS_OP_WRITE:
        s->elems = op->rw.elems; s->packed = op->rw.packed; s->frac = op->rw.frac;
        s->planes = s->packed ? 1 : s->elems;
        break;
    case SWS_OP_SWIZZLE:
        s->arg = selected->swizzle.mask;
        break;
    case SWS_OP_UNPACK:
    case SWS_OP_PACK:
        memcpy(&s->arg, selected->pack.pattern, 4);
        break;
    case SWS_OP_LSHIFT:
    case SWS_OP_RSHIFT:
        s->arg = priv->u16[0];
        break;
    case SWS_OP_CLEAR:
        if (!selected->flexible)
            for (int k = 0; k < 4; k++) s->value[k] = selected->clear_value;
        break;
    case SWS_OP_CONVERT:
        s->arg = op->convert.to; s->aux = op->convert.expand;
        break;
    case SWS_OP_SCALE:
        if (s->kind != SWS_PIXEL_F32) s->active = 1;
        break;
    case SWS_OP_LINEAR:
        s->arg = selected->linear_mask;
        s->table = priv->ptr; s->table_bytes = sizeof(float[4][5]);
        break;
    case SWS_OP_DITHER:
        s->arg = op->dither.size_log2;
        if (s->arg) {
            const size_t side = 1u << s->arg;
            s->table = priv->ptr; s->table_bytes = side * side * sizeof(float);
            for (int k = 0; k < 4; k++)
                s->value[k] = op->dither.y_offset[k] < 0 ? UINT32_MAX : (uint8_t)op->dither.y_offset[k];
        }
        break;
    default:
        break;
    }
    return 0;
}

typedef struct ViveGraphVectorRun {
    const ViveGraphVectorCode *code;
    const SwsOpExec *exec;
    int first, top, last;
    /* The x86 admission tables process up to two 32-byte registers per
     * channel. Widen each logical sample to a dword while evaluating it. */
    uint32_t lanes[4 * (2 * 32)];
} ViveGraphVectorRun;

static inline size_t vector_plane_bytes(const ViveGraphVectorStage *s, size_t pixels)
{
    return (pixels * s->size * (s->packed ? s->elems : 1)) >> s->frac;
}

/* The executable context is already positioned at (first, top). The assembly
 * driver consumes each row's active blocks, then follows the supplied bump. */
static inline ptrdiff_t vector_offset(const ViveGraphVectorRun *r, ptrdiff_t bump,
                                      size_t bytes, int block, int row)
{
    ptrdiff_t pitch = (r->last - r->first) * (ptrdiff_t)bytes + bump;
    return (row - r->top) * pitch + (block - r->first) * (ptrdiff_t)bytes;
}

bool ff_vive_sws_vector_load(uint64_t state, uint64_t stage, uint64_t plane, uint64_t block, uint64_t row)
{
    ViveGraphVectorRun *r = (void *)(uintptr_t)state;
    const ViveGraphVectorStage *s = &r->code->stages[stage];
    int pixels = r->code->pixels;
    size_t n = vector_plane_bytes(s, pixels);
    const uint8_t *src = r->exec->in[plane] + vector_offset(r, r->exec->in_bump[plane], n, block, row);
    return vive_sws_graph_vector_input(src, n, (uint8_t *)r->lanes, 4 * pixels * sizeof(uint32_t),
                                       pixels, s->size, s->elems, s->packed, s->frac, plane);
}

bool ff_vive_sws_vector_store(uint64_t state, uint64_t stage, uint64_t plane, uint64_t block, uint64_t row)
{
    ViveGraphVectorRun *r = (void *)(uintptr_t)state;
    const ViveGraphVectorStage *s = &r->code->stages[stage];
    int pixels = r->code->pixels;
    size_t n = vector_plane_bytes(s, pixels);
    size_t pad = s->packed && s->elems == 3 ? sizeof(uint32_t) : 0;
    uint8_t *dst = r->exec->out[plane] + vector_offset(r, r->exec->out_bump[plane], n, block, row);
    return vive_sws_graph_vector_output((const uint8_t *)r->lanes, 4 * pixels * sizeof(uint32_t), dst, n + pad,
                                        pixels, s->size, s->elems, s->packed, s->frac, plane);
}

bool ff_vive_sws_vector_kernel(uint64_t state, uint64_t stage, uint64_t block, uint64_t row)
{
    ViveGraphVectorRun *r = (void *)(uintptr_t)state;
    const ViveGraphVectorStage *s = &r->code->stages[stage];
    int pixels = r->code->pixels;
    return vive_sws_graph_vector_operation(s->table, s->table_bytes, (const uint8_t *)s->value, sizeof(s->value),
                                           (uint8_t *)r->lanes, 4 * pixels * sizeof(uint32_t), pixels,
                                           s->tag, s->kind, s->active, s->arg, s->aux, block, row);
}

static inline void vive_graph_vector_run(const SwsOpExec *exec, const void *priv, int bx, int y, int ex, int ey)
{
    const ViveGraphVectorCode *code = priv;
    ViveGraphVectorRun r = { .code = code, .exec = exec, .first = bx, .top = y, .last = ex };
    av_assert0(vive_sws_graph_vector_execute((const uint8_t *)code->stages,
               code->count * sizeof(code->stages[0]), (uintptr_t)&r, sizeof(code->stages[0]), code->count, bx, y, ex, ey));
}
#endif
