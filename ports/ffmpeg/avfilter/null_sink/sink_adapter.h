/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "sink.h"

static int vnls_filter_frame(AVFilterLink *link, AVFrame *frame)
{
    uint64_t status;
    return vive_null_sink_frame((uintptr_t)frame, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
