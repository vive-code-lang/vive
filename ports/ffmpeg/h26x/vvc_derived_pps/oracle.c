/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

int pps_refuse_allocation(void);
static void *pps_test_calloc(size_t n, size_t size)
{
    return pps_refuse_allocation() ? NULL : av_calloc(n, size);
}
static void *pps_test_object(size_t size, unsigned flags, void *opaque, void (*release)(AVRefStructOpaque, void *))
{
    return pps_refuse_allocation() ? NULL : av_refstruct_alloc_ext(size, flags, opaque, release);
}
#define av_calloc pps_test_calloc
#define av_refstruct_alloc_ext pps_test_object
#include PPS_SOURCE
int PPS_DECODE(VVCParamSets *, const H266RawPPS *);
int PPS_DECODE(VVCParamSets *ps, const H266RawPPS *raw)
{
    return decode_pps(ps, raw);
}
