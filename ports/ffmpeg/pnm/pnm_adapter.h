/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PNM_ADAPTER_H
#define VIVE_FFMPEG_PNM_ADAPTER_H
#ifdef VIVE_PNM_LOCAL
/* FFmpeg disables signed zeros in its generic C flags. Checked float
 * workers preserve IEEE values and observe the current rounding mode. */
#if defined(__clang__)
#pragma float_control(precise, on, push)
#endif
#include VIVE_PNM_LOCAL
#if defined(__clang__)
#pragma float_control(pop)
#endif
#else
#include "pnm_vive.h"
#endif
#endif
