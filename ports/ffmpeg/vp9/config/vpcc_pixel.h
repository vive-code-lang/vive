/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VPCC_PIXEL_H
#define VIVE_VPCC_PIXEL_H
#include "value-results/vive_vpcc_chroma.h"
#include "vpcc_api.h"
static inline int vpcc_subsampling(enum AVPixelFormat fmt, enum AVChromaLocation location)
{
    int x = 0, y = 0;
    int known = av_pix_fmt_get_chroma_sub_sample(fmt, &x, &y) == 0;
    return (int)vive_vpcc_chroma(known, x, y, location == AVCHROMA_LOC_LEFT).out_subsampling;
}
#endif
