/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "lossless_audiodsp_exports.h"

static int32_t ll_madd_native(int16_t *coeff, const void *history, const int16_t *changes,
                              int count, int direction, int wide)
{
    size_t bytes = (size_t)count * sizeof(*coeff);
    uint64_t sum;
    return vive_ll_madd((uint8_t *)coeff, bytes, history, wide ? bytes * 2 : bytes,
                        (const uint8_t *)changes, bytes, 0, count, (uint64_t)(int64_t)direction,
                        wide, HAVE_BIGENDIAN, &sum) ? (int32_t)(uint32_t)sum : 0;
}
static int32_t ll_madd_i16(int16_t *coeff, const int16_t *history, const int16_t *changes, int count, int direction)
{
    return ll_madd_native(coeff, history, changes, count, direction, 0);
}
static int32_t ll_madd_i32(int16_t *coeff, const int32_t *history, const int16_t *changes, int count, int direction)
{
    return ll_madd_native(coeff, history, changes, count, direction, 1);
}
av_cold void ff_llauddsp_init(LLAudDSPContext *ctx)
{
    *ctx = (LLAudDSPContext){.scalarproduct_and_madd_int16=ll_madd_i16,
                            .scalarproduct_and_madd_int32=ll_madd_i32};
}
