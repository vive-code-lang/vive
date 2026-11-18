/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JLS_ENTROPY_ADAPTER_H
#define VIVE_JLS_ENTROPY_ADAPTER_H
#include "jls_entropy.h"

bool ff_vive_jls_peek32(uint64_t reader, uint64_t *value)
{
    *value = show_bits_long((GetBitContext *)(uintptr_t)reader, 32);
    return true;
}
bool ff_vive_jls_cached_bit(uint64_t reader, uint64_t *value, uint64_t *position)
{
    GetBitContext *gb = (GetBitContext *)(uintptr_t)reader;
    *value = get_bits1(gb);
    *position = get_bits_count(gb);
    return true;
}
bool ff_vive_jls_cached_read(uint64_t reader, uint64_t width, uint64_t *value, uint64_t *position)
{
    GetBitContext *gb = (GetBitContext *)(uintptr_t)reader;
    *value = get_bits_long(gb, width);
    *position = get_bits_count(gb);
    return true;
}
bool ff_vive_jls_cached_skip(uint64_t reader, uint64_t width, uint64_t *position)
{
    GetBitContext *gb = (GetBitContext *)(uintptr_t)reader;
    skip_bits_long(gb, width);
    *position = get_bits_count(gb);
    return true;
}

static inline int jls_read_code(GetBitContext *gb, int k, int limit, int escape)
{
    uint64_t next, code;
    int position = get_bits_count(gb);
    size_t length = ((size_t)gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE;
    uint64_t cap = UNCHECKED_BITSTREAM_READER ? INT_MAX : (uint64_t)gb->size_in_bits + 8;
    if (!vive_jls_entropy_code(gb->buffer, length, position, gb->size_in_bits, cap,
                               k, limit, escape, CACHED_BITSTREAM_READER ? (uintptr_t)gb : 0,
                               &next, &code))
        return -1;
    if (!CACHED_BITSTREAM_READER)
        skip_bits_long(gb, (int)next - position);
    return (int32_t)code;
}

static inline int ls_get_code_regular(GetBitContext *gb, JLSState *state, int q)
{
    uint64_t error, a, b, c, n, delta;
    int k = vive_jls_k(state, q, 0);
    if (k < 0)
        return -0x10000;
#ifdef JLS_BROKEN
    if (!show_bits_long(gb, 32))
        return -1;
#endif
    int code = jls_read_code(gb, k, state->limit, state->qbpp);
    if (!vive_jls_regular_decode(code, state->N[q], state->B[q], state->near, k, &error) ||
        !vive_jls_regular_adapt(state->A[q], state->B[q], state->C[q], state->N[q],
                                state->reset, state->twonear, error, &a, &b, &c, &n, &delta))
        return -0x10000;
    state->A[q] = (int32_t)a;
    state->B[q] = (int32_t)b;
    state->C[q] = (int32_t)c;
    state->N[q] = (int32_t)n;
    return (int32_t)delta;
}

static inline int ls_get_code_runterm(GetBitContext *gb, JLSState *state, int ri, int limit_add)
{
    uint64_t a, b, n, delta;
    int q = 365 + ri;
    int k = vive_jls_k(state, q, ri);
    if (k < 0)
        return -0x10000;
#ifdef JLS_BROKEN
    if (!show_bits_long(gb, 32))
        return -1;
#endif
    int code = jls_read_code(gb, k, state->limit - limit_add - 1, state->qbpp);
    if (!vive_jls_interrupt_adapt(state->A[q], state->B[q], state->N[q], state->reset,
                                  state->twonear, ri, k, code, &a, &b, &n, &delta))
        return -0x10000;
    state->A[q] = (int32_t)a;
    state->B[q] = (int32_t)b;
    state->N[q] = (int32_t)n;
    return (int32_t)delta;
}
#endif
