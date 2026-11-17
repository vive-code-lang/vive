/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_ENCODE_BITS_H
#define VIVE_DOVI_ENCODE_BITS_H
#include "vive_dovi_encoder.h"
#define DVE_LEAF(name, ...) bool ff_vive_dve_##name(__VA_ARGS__); bool ff_vive_dve_##name(__VA_ARGS__)

DVE_LEAF(bits, uint64_t pb, uint64_t width, uint64_t value)
{
    put_bits63((PutBitContext *)(uintptr_t)pb, width, value & ((UINT64_C(1) << width) - 1));
    return true;
}

DVE_LEAF(pos, uint64_t pb, uint64_t *count)
{
    *count = put_bits_count((PutBitContext *)(uintptr_t)pb);
    return true;
}

DVE_LEAF(flush, uint64_t pb)
{
    flush_put_bits((PutBitContext *)(uintptr_t)pb);
    return true;
}
#endif
