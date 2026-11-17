/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_cbs_ps.h>
#ifndef VIVE_FFMPEG_HEVC_PS_JOB
#define VIVE_FFMPEG_HEVC_PS_JOB
typedef struct HPSJob {
    CodedBitstreamContext *ctx;
    GetBitContext *gb;
    PutBitContext *pb;
    int error;
} HPSJob;
#endif

#ifdef READ
#define HPS_READER .gb = rw
#else
#define HPS_READER .pb = rw
#endif

static int FUNC(vps)(CodedBitstreamContext *ctx, RWContext *rw,
                     H265RawVPS *current)
{
    HPSJob j = { .ctx = ctx, HPS_READER, .error = AVERROR_INVALIDDATA };
    return vive_hps_vps((uintptr_t)&j, (uintptr_t)current) ? 0 : j.error;
}

static int FUNC(sps)(CodedBitstreamContext *ctx, RWContext *rw,
                     H265RawSPS *current)
{
    HPSJob j = { .ctx = ctx, HPS_READER, .error = AVERROR_INVALIDDATA };
    return vive_hps_sps((uintptr_t)&j, (uintptr_t)current) ? 0 : j.error;
}

static int FUNC(pps)(CodedBitstreamContext *ctx, RWContext *rw,
                     H265RawPPS *current)
{
    HPSJob j = { .ctx = ctx, HPS_READER, .error = AVERROR_INVALIDDATA };
    return vive_hps_pps((uintptr_t)&j, (uintptr_t)current) ? 0 : j.error;
}

static int FUNC(st_ref_pic_set)(CodedBitstreamContext *ctx, RWContext *rw,
                                H265RawSTRefPicSet *current, int st_rps_idx,
                                const H265RawSPS *sps)
{
    HPSJob j = { .ctx = ctx, HPS_READER, .error = AVERROR_INVALIDDATA };
    return vive_hps_st_ref_pic_set((uintptr_t)&j, (uintptr_t)current, st_rps_idx, (uintptr_t)sps) ? 0 : j.error;
}

#undef HPS_READER

#ifdef WRITE
#include <hevc_ps_adapter.h>
#endif
