/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "surround.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vsr_ctx(uint64_t raw)
{
    return (AVFilterContext *)(uintptr_t)raw;
}

static AVFrame *vsr_frame(uint64_t raw)
{
    return (AVFrame *)(uintptr_t)raw;
}

#include "surround_setup.h"
#include "surround_frame_io.h"
