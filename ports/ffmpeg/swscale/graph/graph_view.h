/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_GRAPH_VIEW_H
#define VIVE_SWS_GRAPH_VIEW_H
#include <vive_swscale_graph.h>
#include "libavutil/intreadwrite.h"

typedef struct ViveGraphOperands {
    uint64_t argument, option;
    const uint8_t *constants;
    size_t bytes;
} ViveGraphOperands;

/* Bind the active tagged payload of FFmpeg's operation to a checked view.
 * Rational pairs retain their original representation and byte order. */
static inline ViveGraphOperands vive_graph_operands(const SwsOp *op)
{
    ViveGraphOperands v = {0};
    switch (op->op) {
    case SWS_OP_READ: case SWS_OP_WRITE:
        v.argument = op->rw.elems; v.option = op->rw.packed; break;
    case SWS_OP_PACK: case SWS_OP_UNPACK:
        v.argument = AV_RL32(op->pack.pattern); break;
    case SWS_OP_SWIZZLE:
        v.argument = AV_RL32(op->swizzle.in); break;
    case SWS_OP_CLEAR: case SWS_OP_MIN: case SWS_OP_MAX:
        v.constants = (const uint8_t *)op->c.q4; v.bytes = sizeof(op->c.q4); break;
    case SWS_OP_SCALE:
        v.constants = (const uint8_t *)&op->c.q; v.bytes = sizeof(op->c.q); break;
    case SWS_OP_LINEAR:
        v.constants = (const uint8_t *)op->lin.m; v.bytes = sizeof(op->lin.m);
        v.argument = op->lin.mask; break;
    case SWS_OP_LSHIFT: case SWS_OP_RSHIFT:
        v.argument = op->c.u; break;
    case SWS_OP_DITHER:
        v.argument = AV_RL32(op->dither.y_offset); v.option = op->dither.size_log2; break;
    case SWS_OP_CONVERT:
        v.argument = op->convert.to; v.option = op->convert.expand; break;
    default: break;
    }
    return v;
}

#endif
