/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SNOW_INVERSE_DSP_H
#define VIVE_FFMPEG_SNOW_INVERSE_DSP_H
#include "libavcodec/snow_dwt.h"

void ff_vive_snow_compose97_packed_row(IDWTELEM *, IDWTELEM *, int);
void ff_vive_snow_compose97_packed_vertical(IDWTELEM *, IDWTELEM *, IDWTELEM *, IDWTELEM *,
                                            IDWTELEM *, IDWTELEM *, int);
#endif
