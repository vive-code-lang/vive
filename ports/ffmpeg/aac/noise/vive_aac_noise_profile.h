/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_NOISE_PROFILE_API_H
#define VIVE_AAC_NOISE_PROFILE_API_H
#include "libavutil/float_dsp.h"

/* The private scalar/SIMD symbols and their function pointers belong to libavutil. */
int avpriv_vive_aac_noise_profile(const AVFloatDSPContext *dsp);
#endif
