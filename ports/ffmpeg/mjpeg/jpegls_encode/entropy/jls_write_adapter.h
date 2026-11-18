/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_JPEGLS_ENCODE_LOCAL
#include VIVE_JPEGLS_ENCODE_LOCAL
#else
#include "jls_write.h"
#endif

typedef struct JlsWritePosition {
    uint64_t used, cache, left, missing;
} JlsWritePosition;

#define JLS_WRITER(pb) (pb)->buf_ptr, (size_t)((pb)->buf_end - (pb)->buf_ptr), BUF_BITS, (pb)->bit_buf, (pb)->bit_left
#define JLS_POSITION(p) &(p).used, &(p).cache, &(p).left, &(p).missing

static inline void jls_publish_position(PutBitContext *pb, JlsWritePosition position)
{
    pb->buf_ptr += position.used;
    pb->bit_buf = position.cache;
    pb->bit_left = position.left;
    for (uint64_t i = 0; i < position.missing; i++) {
        av_log(NULL, AV_LOG_ERROR, "Internal error, put_bits buffer too small\n");
        av_assert2(0);
    }
}

static inline void ls_encode_regular(JLSState *state, PutBitContext *pb, int q, int error)
{
    uint64_t a, b, c, n;
    JlsWritePosition p;
    av_assert0(vive_jls_write_regular(JLS_WRITER(pb), state->A[q], (int64_t)state->B[q],
                                      (int64_t)state->C[q], state->N[q], state->reset,
                                      state->twonear, state->range, state->near,
                                      state->limit, state->qbpp, (int64_t)error, JLS_POSITION(p),
                                      &a, &b, &c, &n));
    jls_publish_position(pb, p);
    state->A[q] = a;
    state->B[q] = (int32_t)b;
    state->C[q] = (int32_t)c;
    state->N[q] = n;
}

static inline void ls_encode_runterm(JLSState *state, PutBitContext *pb,
                                     int kind, int error, int exponent)
{
    const int q = 365 + kind;
    uint64_t a, b, n;
    JlsWritePosition p;
    av_assert0(vive_jls_write_interrupt(JLS_WRITER(pb), state->A[q], state->B[q], state->N[q],
                                        state->reset, kind, exponent, state->limit, state->qbpp,
                                        (int64_t)error, JLS_POSITION(p), &a, &b, &n));
    jls_publish_position(pb, p);
    state->A[q] = a;
    state->B[q] = b;
    state->N[q] = n;
}

static inline void ls_encode_run(JLSState *state, PutBitContext *pb, int length,
                                 int component, int trail)
{
    uint64_t next;
    JlsWritePosition p;
    av_assert0(vive_jls_write_run(JLS_WRITER(pb), length, state->run_index[component],
                                  trail, JLS_POSITION(p), &next));
    jls_publish_position(pb, p);
    state->run_index[component] = next;
}

#undef JLS_WRITER
#undef JLS_POSITION
