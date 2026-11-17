/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "graph_view.h"

/* These accessors expose the tagged fields of FFmpeg's private operation
 * union. The Surface planner decides which lists the copy backend accepts. */
bool ff_vive_sws_graph_op(uint64_t list, uint64_t i, uint64_t *tag, uint64_t *elems,
                          uint64_t *packed, uint64_t *frac, uint64_t *size)
{
    const SwsOp *op = &((const SwsOp *)(uintptr_t)list)[i];
    *tag = op->op;
    *elems = *packed = *frac = 0;
    *size = op->type == SWS_PIXEL_NONE ? 0 : ff_sws_pixel_type_size(op->type);
    if (op->op == SWS_OP_READ || op->op == SWS_OP_WRITE) {
        *elems = op->rw.elems; *packed = op->rw.packed; *frac = op->rw.frac;
    } else if (op->op == SWS_OP_CONVERT) {
        *packed = op->convert.expand;
    }
    return true;
}

bool ff_vive_sws_graph_order(uint64_t list, uint64_t i, uint64_t *lanes)
{
    const SwsOp *op = &((const SwsOp *)(uintptr_t)list)[i];
    *lanes = 0;
    for (int j = 0; j < 4; j++) *lanes |= (uint64_t)op->swizzle.in[j] << (8 * j);
    return true;
}

bool ff_vive_sws_graph_constant(uint64_t list, uint64_t i, uint64_t lane, uint64_t *num, uint64_t *den)
{
    const SwsOp *op = &((const SwsOp *)(uintptr_t)list)[i];
    *num = (uint32_t)op->c.q4[lane].num;
    *den = (uint32_t)op->c.q4[lane].den;
    return true;
}

bool ff_vive_sws_graph_type(uint64_t list, uint64_t i, uint64_t *kind, uint64_t *bytes)
{
    const SwsOp *op = &((const SwsOp *)(uintptr_t)list)[i];
    *kind = op->type;
    *bytes = op->type == SWS_PIXEL_NONE ? 0 : ff_sws_pixel_type_size(op->type);
    return true;
}

bool ff_vive_sws_graph_forward(uint64_t state, uint64_t i)
{
    static const SwsComps entry = {.flags = {SWS_COMP_GARBAGE, SWS_COMP_GARBAGE,
                                            SWS_COMP_GARBAGE, SWS_COMP_GARBAGE}};
    SwsOpList *list = (void *)(uintptr_t)state;
    SwsOp *op = &list->ops[i];
    const SwsComps *prior = i ? &list->ops[i - 1].comps : &entry;
    ViveGraphOperands v = vive_graph_operands(op);
    if (op->op == SWS_OP_WRITE)
        for (int c = 0; c < op->rw.elems; c++)
            av_assert1(!(prior->flags[c] & SWS_COMP_GARBAGE));
    return vive_sws_graph_forward(v.constants, v.bytes, (const uint8_t *)prior, sizeof(*prior),
            (const uint8_t *)&list->comps_src, sizeof(SwsComps), (uint8_t *)&op->comps, sizeof(SwsComps),
            op->op, op->type, v.argument, v.option, AV_RL32(list->order_src.in),
            offsetof(SwsComps, min), offsetof(SwsComps, max), AV_HAVE_BIGENDIAN);
}

bool ff_vive_sws_graph_backward(uint64_t state, uint64_t i, uint64_t next, uint64_t *mask)
{
    SwsOpList *list = (void *)(uintptr_t)state;
    SwsOp *op = &list->ops[i];
    ViveGraphOperands v = vive_graph_operands(op);
    if (!vive_sws_graph_backward(v.constants, v.bytes, op->op, v.argument, next, AV_HAVE_BIGENDIAN, mask))
        return false;
    for (int c = 0; c < 4; c++) op->comps.unused[c] = (*mask >> c) & 1;
    return true;
}

