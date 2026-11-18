/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_GRAPH_DIAGNOSTICS_H
#define VIVE_SWS_GRAPH_DIAGNOSTICS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_sws_graph_diagnostics(uint64_t, uint64_t);
bool vive_sws_graph_diagnostic_op(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                  uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_diag_item(uint64_t, uint64_t);
bool ff_vive_sws_diag_emit(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_sws_diag_float(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif

#if defined(VIVE_GRAPH_DIAGNOSTICS_IMPLEMENTATION) && !defined(VIVE_SWS_GRAPH_DIAGNOSTICS_IMPL)
#define VIVE_SWS_GRAPH_DIAGNOSTICS_IMPL
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/log.h"

typedef struct ViveGraphDiagnostics {
    void *log;
    const SwsOpList *ops;
    int level, detail;
} ViveGraphDiagnostics;

bool ff_vive_sws_diag_emit(uint64_t host, uint64_t extra, const uint8_t *text, size_t len)
{
    const ViveGraphDiagnostics *s = (const void *)(uintptr_t)host;
    av_log(s->log, extra ? s->detail : s->level, "%.*s", (int)len, (const char *)text);
    return true;
}

bool ff_vive_sws_diag_float(uint8_t *dst, size_t len, uint64_t at,
                            uint64_t num, uint64_t den, uint64_t *end)
{
    char *text = (char *)dst + at;
    snprintf(text, FFMIN(len - at, 32), "%f", (double)(int32_t)num / (int32_t)den);
    *end = at + strlen(text);
    return true;
}

static inline uint32_t diag_lanes(const uint8_t bytes[4])
{
    return bytes[0] | ((uint32_t)bytes[1] << 8) | ((uint32_t)bytes[2] << 16) | ((uint32_t)bytes[3] << 24);
}

bool ff_vive_sws_diag_item(uint64_t host, uint64_t i)
{
    const ViveGraphDiagnostics *s = (const void *)(uintptr_t)host;
    const SwsOp *op = &s->ops->ops[i], *next = &s->ops->ops[FFMIN(i + 1, s->ops->num_ops - 1)];
    const AVRational *q = NULL;
    size_t qsize = 0;
    unsigned used = 0, after = 0, flags = 0, a = 0, b = 0, c = 0, d = 0;
    /* The longest fragment is the 4x5 matrix. FFmpeg formats each rational
     * in 32 bytes. Allow space for its labels, brackets, and separators. */
    uint8_t text[4 * 5 * 32 + 128];
    for (int k = 0; k < 4; k++) {
        used |= (unsigned)op->comps.unused[k] << k;
        after |= (unsigned)next->comps.unused[k] << k;
        flags |= (op->comps.flags[k] & 255u) << (8 * k);
    }
    switch (op->op) {
    case SWS_OP_READ:
    case SWS_OP_WRITE:
        a = op->rw.elems; b = op->rw.packed; c = op->rw.frac;
        d = diag_lanes((op->op == SWS_OP_READ ? s->ops->order_src : s->ops->order_dst).in);
        break;
    case SWS_OP_SWIZZLE: a = diag_lanes(op->swizzle.in); break;
    case SWS_OP_UNPACK:
    case SWS_OP_PACK:    a = diag_lanes(op->pack.pattern); break;
    case SWS_OP_LSHIFT:
    case SWS_OP_RSHIFT:  a = op->c.u; break;
    case SWS_OP_CLEAR:
    case SWS_OP_MIN:
    case SWS_OP_MAX:
    case SWS_OP_SCALE:   q = op->c.q4; qsize = sizeof(op->c.q4); break;
    case SWS_OP_CONVERT: a = op->convert.to; b = op->convert.expand; break;
    case SWS_OP_LINEAR:  a = op->lin.mask; q = op->lin.m[0]; qsize = sizeof(op->lin.m); break;
    case SWS_OP_DITHER:  a = op->dither.size_log2; b = diag_lanes((const uint8_t *)op->dither.y_offset); break;
    default:             break;
    }
    return vive_sws_graph_diagnostic_op((const uint8_t *)q, qsize,
            (const uint8_t *)op->comps.min, sizeof(op->comps.min), (const uint8_t *)op->comps.max, sizeof(op->comps.max),
            text, sizeof(text), host, op->op, op->type, used, after, flags, a, b, c, d, HAVE_BIGENDIAN);
}

static inline void vive_graph_diagnostics(void *log, int level, int detail, const SwsOpList *ops)
{
    ViveGraphDiagnostics s = { log, ops, level, detail };
    av_assert0(vive_sws_graph_diagnostics((uintptr_t)&s, ops->num_ops));
}
#endif
