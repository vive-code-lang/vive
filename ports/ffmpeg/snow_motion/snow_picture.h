/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include "libavcodec/snow.h"
void ff_vive_snow_predict_plane(SnowContext *, IDWTELEM *, int plane, int add);
void ff_vive_snow_predict_slice_buffered(SnowContext *, slice_buffer *, IDWTELEM *, int plane, int add, int y);
void ff_vive_snow_predict_window(SnowContext *, IDWTELEM *, uint8_t *, const uint8_t *,
                                 int x, int y, int bw, int bh, int width, int height,
                                 int residual_stride, int picture_stride, int weight_stride,
                                 int bx, int by, int add, int absolute, int plane);
