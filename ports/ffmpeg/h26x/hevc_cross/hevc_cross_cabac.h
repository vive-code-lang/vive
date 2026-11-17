/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_CROSS_CABAC_H
#define VIVE_HEVC_CROSS_CABAC_H
#include <vive_hevc_cross.h>

bool ff_vive_hevc_cross_magnitude(uint64_t job, uint64_t index, uint64_t bin, uint64_t *bit)
{
    HEVCLocalContext *lc = (HEVCLocalContext *)(uintptr_t)job;
    *bit = GET_CABAC(LOG2_RES_SCALE_ABS_OFFSET + 4 * index + bin);
    return true;
}

bool ff_vive_hevc_cross_sign(uint64_t job, uint64_t index, uint64_t *bit)
{
    HEVCLocalContext *lc = (HEVCLocalContext *)(uintptr_t)job;
    *bit = GET_CABAC(RES_SCALE_SIGN_FLAG_OFFSET + index);
    return true;
}
#endif
