/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "jls_encode.h"
#include "libavutil/pixdesc.h"

typedef struct {
    JLSState *state;
    PutBitContext *bits;
    const AVFrame *frame;
    uint8_t *previous;
    AVCodecContext *avctx;
    AVPacket *packet;
} ViveJlsEncoding;

bool ff_vive_jls_emit_run(uint64_t job, uint64_t component, uint64_t count,
                          uint64_t interrupted, uint64_t *index)
{
    ViveJlsEncoding *e = (ViveJlsEncoding *)(uintptr_t)job;
    ls_encode_run(e->state, e->bits, count, component, interrupted);
    *index = e->state->run_index[component];
    return true;
}

bool ff_vive_jls_emit_interrupt(uint64_t job, uint64_t component, uint64_t kind,
                                uint64_t error, uint64_t exponent, uint64_t next_index)
{
    ViveJlsEncoding *e = (ViveJlsEncoding *)(uintptr_t)job;
    ls_encode_runterm(e->state, e->bits, kind, (int)(int64_t)error, exponent);
    e->state->run_index[component] = next_index;
    return true;
}

bool ff_vive_jls_emit_regular(uint64_t job, uint64_t context, uint64_t error)
{
    ViveJlsEncoding *e = (ViveJlsEncoding *)(uintptr_t)job;
    ls_encode_regular(e->state, e->bits, context, (int)(int64_t)error);
    return true;
}

bool ff_vive_jls_context_bias(uint64_t job, uint64_t context, uint64_t *bias)
{
    ViveJlsEncoding *e = (ViveJlsEncoding *)(uintptr_t)job;
    *bias = (int64_t)e->state->C[context];
    return true;
}

bool ff_vive_jls_encode_component(uint64_t job, uint64_t y, uint64_t component, uint64_t edge,
                                  uint64_t width, uint64_t step, uint64_t unit, uint64_t extent,
                                  uint64_t *next_edge)
{
    ViveJlsEncoding *e = (ViveJlsEncoding *)(uintptr_t)job;
    const JLSState *state = e->state;
    const size_t offset = component * unit;
    const uint8_t *src = e->frame->data[0] + (ptrdiff_t)y * e->frame->linesize[0] + offset;
    return vive_jls_encode_line(e->previous + offset, extent, src, extent,
                                job, width, step, unit == 2, HAVE_BIGENDIAN, edge, component,
                                state->near, state->T1, state->T2, state->T3, state->maxval,
                                state->range, state->twonear, next_edge);
}
