/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AMPLITUDE_ADAPTER_H
#define FF_VIVE_AMPLITUDE_ADAPTER_H
#include "amplitude.h"
#include "libavutil/intfloat.h"

typedef bool (*FFAmplitudePlane)(AVFilterLink *, const AVFrame *, AVFrame *, unsigned);

int ff_vive_amplitude_frame(AVFilterLink *input, AVFrame *frame, AVFilterLink *allocator,
                            unsigned planes, FFAmplitudePlane process);
#endif
