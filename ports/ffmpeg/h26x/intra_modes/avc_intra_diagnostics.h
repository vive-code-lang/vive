/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_INTRA_DIAGNOSTICS_H
#define VIVE_FFMPEG_AVC_INTRA_DIAGNOSTICS_H
#include "libavutil/internal.h"
#include "libavutil/log.h"

static inline void ff_vive_avc_intra_fault(void *logctx, int small, unsigned fault)
{
    if (small) {
        av_log(logctx, AV_LOG_ERROR,
               fault == 1 ? "top block unavailable for requested intra mode %d\n" :
                            "left block unavailable for requested intra4x4 mode %d\n", -1);
    } else {
        static const char *const errors[] = {
            "out of range intra chroma pred mode\n",
            "top block unavailable for requested intra mode\n",
            "left block unavailable for requested intra mode\n"
        };
        av_log(logctx, AV_LOG_ERROR, "%s", errors[fault - 1]);
    }
}

static inline void ff_vive_avc_intra_trace(void *logctx, int8_t left, int8_t top, int8_t minimum)
{
    ff_tlog(logctx, "mode:%d %d min:%d\n", (int)left, (int)top, (int)minimum);
}

#endif
