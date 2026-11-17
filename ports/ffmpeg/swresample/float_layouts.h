/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWR_FLOAT_LAYOUTS_H
#define VIVE_SWR_FLOAT_LAYOUTS_H
#include "available_cpu.h"
#include "vive_swr.h"

int swri_vive_float_layout(const ResampleContext *c, int linear);
int swri_vive_float_layout(const ResampleContext *c, int linear)
{
    return linear ? c->vive_layout.linear : c->vive_layout.common;
}

void swri_resample_dsp_init(ResampleContext *c)
{
    uint64_t common, linear;
    vive_swr_fir_layout(c->format, swr_cpu_capabilities(), &common, &linear);
    c->vive_layout.common = common;
    c->vive_layout.linear = linear;
}
#endif
