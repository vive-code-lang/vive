/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "graph_view.h"

static unsigned graph_unused(const SwsComps *facts)
{
    return facts->unused[0] | facts->unused[1] << 1 | facts->unused[2] << 2 | facts->unused[3] << 3;
}

static unsigned graph_flags(const SwsComps *facts, unsigned bit)
{
    unsigned lanes = 0;
    for (int c = 0; c < 4; c++) lanes |= !!(facts->flags[c] & bit) << c;
    return lanes;
}

static uint64_t graph_ratio_word(AVRational q)
{
    return (uint32_t)q.num | ((uint64_t)(uint32_t)q.den << 32);
}

static int graph_remove(SwsOpList *list, int index, int count)
{
    ff_sws_op_list_remove_at(list, index, count);
    return 1;
}

static int graph_insert(SwsOpList *list, int index, SwsOp new_op)
{
    int ret = ff_sws_op_list_insert_at(list, index, &new_op);
    return ret < 0 ? ret : 1;
}

static int graph_matrix_rule(SwsOpList *list, int index, const SwsOp *prev, SwsOp *op, const SwsOp *next)
{
    SwsLinearOp before = op->lin;
    SwsConst clear;
    uint64_t action, mask, payload;
    const void *after = next->op == SWS_OP_LINEAR ? next->lin.m : NULL;
    av_assert0(vive_sws_graph_linear_rule((const uint8_t *)before.m, sizeof(before.m),
               after, after ? sizeof(before.m) : 0, (uint8_t *)op->lin.m, sizeof(before.m),
               (uint8_t *)&clear, sizeof(clear), graph_flags(&prev->comps, SWS_COMP_ZERO),
               graph_unused(&next->comps), before.mask, AV_HAVE_BIGENDIAN, &action, &mask, &payload));
    op->lin.mask = mask;
    switch (action) {
    case 0: return 0;
    case 1: return graph_remove(list, index, 1);
    case 2: return graph_remove(list, index + 1, 1);
    case 3: return 1;
    case 4: return graph_insert(list, index + 1, (SwsOp){ .op = SWS_OP_CLEAR, .type = op->type,
                                                         .comps = op->comps, .c = clear });
    case 5:
        op->op = SWS_OP_SCALE;
        op->c = (SwsConst){ .q = { (int32_t)payload, (int32_t)(payload >> 32) } };
        return 1;
    case 6: {
        SwsOp swiz = {.op = SWS_OP_SWIZZLE, .type = op->type};
        AV_WL32(swiz.swizzle.in, payload);
        return graph_insert(list, index, swiz);
    }
    default: av_unreachable("invalid graph list edit");
    }
}

static int graph_local_rule(SwsOpList *list, int i, const SwsOp *prev, SwsOp *op, const SwsOp *next)
{
    unsigned ignored = graph_unused(&next->comps);
    uint64_t action, value, extra;
    switch (op->op) {
    case SWS_OP_READ:
        av_assert0(vive_sws_graph_read_rule(op->rw.elems, op->rw.packed, ignored,
                   AV_RL32(list->order_src.in), &action, &value, &extra));
        if (action == op->rw.elems) return 0;
        op->rw.elems = action;
        AV_WL32(list->order_src.in, value);
        {
            SwsOp swiz = {.op = SWS_OP_SWIZZLE, .type = op->type};
            AV_WL32(swiz.swizzle.in, extra);
            return graph_insert(list, i + 1, swiz);
        }
    case SWS_OP_SWIZZLE:
        av_assert0(vive_sws_graph_swizzle_rule(AV_RL32(op->swizzle.in), ignored, next->op,
                   next->op == SWS_OP_SWIZZLE ? AV_RL32(next->swizzle.in) : 0,
                   prev->op == SWS_OP_READ && !prev->rw.packed ? prev->rw.elems : 0,
                   next->op == SWS_OP_WRITE && !next->rw.packed ? next->rw.elems : 0,
                   AV_RL32(list->order_src.in), AV_RL32(list->order_dst.in), &action, &value, &extra));
        if (!action) return 0;
        if (action == 1) return graph_remove(list, i, 1);
        AV_WL32(op->swizzle.in, value);
        if (action == 2) return graph_remove(list, i + 1, 1);
        if (action == 3) AV_WL32(list->order_src.in, extra);
        else             AV_WL32(list->order_dst.in, extra);
        return 1;
    case SWS_OP_CLEAR: {
        const void *after = next->op == SWS_OP_CLEAR ? next->c.q4 : NULL;
        av_assert0(vive_sws_graph_clear_rule(after, after ? sizeof(next->c.q4) : 0,
                   (uint8_t *)op->c.q4, sizeof(op->c.q4), graph_flags(&prev->comps, SWS_COMP_ZERO),
                   graph_flags(&prev->comps, SWS_COMP_GARBAGE), ignored, AV_HAVE_BIGENDIAN, &action));
        return action ? graph_remove(list, i + (action == 2), 1) : 0;
    }
    case SWS_OP_MIN: case SWS_OP_MAX: {
        const AVRational *bound = op->op == SWS_OP_MIN ? prev->comps.max : prev->comps.min;
        av_assert0(vive_sws_graph_clamp_rule((const uint8_t *)op->c.q4, sizeof(op->c.q4),
                   (const uint8_t *)bound, sizeof(op->c.q4), op->op, ignored, AV_HAVE_BIGENDIAN, &action));
        return action ? graph_remove(list, i, 1) : 0;
    }
    case SWS_OP_DITHER:
        av_assert0(vive_sws_graph_dither_rule(AV_RL32(op->dither.y_offset), graph_flags(&prev->comps, SWS_COMP_EXACT),
                   ignored, &action, &value));
        if (action == 1) return graph_remove(list, i, 1);
        if (action == 2) AV_WL32(op->dither.y_offset, value);
        return action != 0;
    case SWS_OP_LINEAR: return graph_matrix_rule(list, i, prev, op, next);
    default: {
        ViveGraphOperands a = vive_graph_operands(op), b = vive_graph_operands(next);
        av_assert0(vive_sws_graph_scalar_rule(op->op, op->type, op->op == SWS_OP_SCALE ? graph_ratio_word(op->c.q) : a.argument,
                   a.option, next->op, next->type, next->op == SWS_OP_SCALE ? graph_ratio_word(next->c.q) : b.argument,
                   b.option, &action, &value, &extra));
        if (action == 1 || action == 2) return graph_remove(list, i, action);
        if (action == 3) {
            if (op->op == SWS_OP_CONVERT) {
                op->convert.to = value; op->convert.expand = extra;
            } else op->c.u = value;
            return graph_remove(list, i + 1, 1);
        }
        if (action == 4) {
            op->op = extra; op->c.u = value;
        }
        return action != 0;
    }
    }
}

static int graph_commute(SwsOp *op, SwsOp *next, int phase)
{
    uint64_t moved, kind;
    ViveGraphOperands v = vive_graph_operands(next);
    if (phase == 1 && op->op == SWS_OP_CLEAR) {
        av_assert0(vive_sws_graph_move_clear(v.constants, v.bytes, (uint8_t *)op->c.q4, sizeof(op->c.q4),
                   next->op, next->type, v.argument, v.option, op->type, AV_HAVE_BIGENDIAN, &moved, &kind));
    } else if (phase == 2 && op->op == SWS_OP_SWIZZLE) {
        uint8_t before[sizeof(SwsConst)];
        void *data = NULL;
        size_t bytes = 0;
        if (next->op == SWS_OP_MIN || next->op == SWS_OP_MAX) {
            data = next->c.q4; bytes = sizeof(next->c.q4);
        } else if (next->op == SWS_OP_DITHER) {
            data = next->dither.y_offset; bytes = sizeof(next->dither.y_offset);
        }
        if (bytes) memcpy(before, data, bytes);
        av_assert0(vive_sws_graph_move_swizzle(before, bytes, data, bytes, AV_RL32(op->swizzle.in), next->op,
                   v.argument, op->type, graph_unused(&next->comps), AV_HAVE_BIGENDIAN, &moved, &kind));
    } else if (phase == 2 && op->op == SWS_OP_SCALE) {
        av_assert0(vive_sws_graph_move_scale(graph_ratio_word(op->c.q), next->op, v.argument, &moved));
        kind = v.argument;
    } else return 0;
    if (!moved) return 0;
    op->type = kind;
    FFSWAP(SwsOp, *op, *next);
    return 1;
}

bool ff_vive_sws_graph_facts(uint64_t state, uint64_t *count)
{
    SwsOpList *list = (void *)(uintptr_t)state;
    ff_sws_op_list_update_comps(list);
    *count = list->num_ops;
    return true;
}

bool ff_vive_sws_graph_next_unused(uint64_t state, uint64_t i, uint64_t *mask)
{
    const SwsOpList *list = (const void *)(uintptr_t)state;
    *mask = i + 1 < list->num_ops ? graph_unused(&list->ops[i + 1].comps) : 0;
    return true;
}

bool ff_vive_sws_graph_drop(uint64_t state, uint64_t index)
{
    ff_sws_op_list_remove_at((void *)(uintptr_t)state, index, 1);
    return true;
}

bool ff_vive_sws_graph_visit(uint64_t state, uint64_t i, uint64_t phase, uint64_t *code)
{
    static const SwsOp dummy = {0};
    SwsOpList *list = (void *)(uintptr_t)state;
    SwsOp *op = &list->ops[i];
    if (phase)
        *code = graph_commute(op, &list->ops[i + 1], phase);
    else
        *code = (int64_t)graph_local_rule(list, i, i ? &list->ops[i - 1] : &dummy,
                                         op, i + 1 < list->num_ops ? &list->ops[i + 1] : &dummy);
    return true;
}
