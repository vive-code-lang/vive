/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_DSP_PROVIDERS_H
#define VIVE_VP9_DSP_PROVIDERS_H
#include <string.h>
#if CONFIG_LIBVIVE_VP9_LOOP_FILTER
#include "vp9_filter_dsp.h"
#endif
#if CONFIG_LIBVIVE_VP9_PIXEL_DSP
#include "vp9_subpel_dsp.h"
#include "vp9_prediction_dsp.h"
#include "vp9_transform_dsp.h"
#endif

static void vp9_install_checked_dsp(VP9DSPContext *dsp, int bpp)
{
#if CONFIG_LIBVIVE_VP9_LOOP_FILTER
    vp9_install_loop_filters(dsp, bpp);
#endif
#if CONFIG_LIBVIVE_VP9_PIXEL_DSP
    vp9_install_subpel(dsp, bpp);
    vp9_install_intra(dsp, bpp);
    vp9_install_transforms(dsp, bpp);
#endif
}
#endif
