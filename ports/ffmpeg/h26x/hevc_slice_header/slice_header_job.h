/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_SLICE_HEADER_JOB_H
#define VIVE_HEVC_SLICE_HEADER_JOB_H
#include <vive_hevc_slice_header.h>
#include <h26x_bit_context.h>
typedef struct ViveSliceHeaderJob {
    const HEVCContext *decoder;
    SliceHeader *sh;
    GetBitContext *gb;
    const HEVCPPS *pps;
    const HEVCSPS *sps;
    const HEVCVPS *vps;
    unsigned layer;
} ViveSliceHeaderJob;

static int ff_vive_sh_begin(ViveSliceHeaderJob *job)
{
    FFViveH26xBits bits = ff_vive_h26x_bits(job->gb);
    uint64_t status, next;
    if (!vive_hevc_slice_head(bits.data, bits.bytes, bits.pos, bits.limit, (uintptr_t)job,
                              AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, &status, &next))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(job->gb, next);
    return (int)status;
}
static int ff_vive_sh_finish(ViveSliceHeaderJob *job)
{
    FFViveH26xBits bits = ff_vive_h26x_bits(job->gb);
    uint64_t status, next;
    if (!vive_hevc_slice_tail(bits.data, bits.bytes, bits.pos, bits.end, bits.limit,
                              (uintptr_t)job, AVERROR_INVALIDDATA, &status, &next))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(job->gb, next);
    return (int)status;
}
#endif
