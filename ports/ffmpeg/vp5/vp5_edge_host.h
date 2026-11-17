/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP5DSP, Copyright (C) 2006 Aurelien Jacobs and 2010 Mans Rullgard. */
#include "libavutil/avassert.h"
#include "vp5_adapter.h"

static void vp5_filter(uint8_t *p, ptrdiff_t across, ptrdiff_t along, int threshold)
{
    ptrdiff_t lo = FFMIN(-2 * across, across) + FFMIN(0, 11 * along);
    ptrdiff_t hi = FFMAX(-2 * across, across) + FFMAX(0, 11 * along);
    av_assert0(vive_vp5_edge(p + lo, hi - lo + 1, -lo, across, along, threshold));
}

static void vp5_edge_filter_hor(uint8_t *p, ptrdiff_t stride, int threshold)
{
    vp5_filter(p, 1, stride, threshold);
}

static void vp5_edge_filter_ver(uint8_t *p, ptrdiff_t stride, int threshold)
{
    vp5_filter(p, stride, 1, threshold);
}
