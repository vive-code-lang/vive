/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_CROSS_CABAC_H
#define VIVE_HEVC_CROSS_CABAC_H
#include <vive_hevc_cross.h>

bool ff_vive_hevc_cross_contexts(uint64_t *magnitude, uint64_t *sign)
{
    *magnitude = LOG2_RES_SCALE_ABS_OFFSET;
    *sign = RES_SCALE_SIGN_FLAG_OFFSET;
    return true;
}

bool ff_vive_hevc_cross_bit(uint64_t job, uint64_t slot, uint64_t *bit)
{
    HEVCLocalContext *lc = (HEVCLocalContext *)(uintptr_t)job;
    *bit = GET_CABAC(slot);
    return true;
}

bool ff_vive_hevc_cross_scale(uint64_t job, uint64_t scale)
{
    HEVCLocalContext *lc = (HEVCLocalContext *)(uintptr_t)job;
    lc->tu.res_scale_val = (int64_t)scale;
    return true;
}
#endif
