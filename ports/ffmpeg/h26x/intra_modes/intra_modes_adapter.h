/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/error.h"
#include "libavutil/log.h"
#ifdef VIVE_INTRA_MODES_LOCAL
#include VIVE_INTRA_MODES_LOCAL
#else
#include "vive_intra_modes.h"
#endif

static int avc_intra4_modes(int8_t *first, void *logctx, int top, int left)
{
    uint64_t fault;
    if (!vive_avc_intra4_modes((uint8_t *)first, 25, top, left, &fault))
        return AVERROR_INVALIDDATA;
    if (fault)
        av_log(logctx, AV_LOG_ERROR, fault == 1 ?
               "top block unavailable for requested intra mode %d\n" :
               "left block unavailable for requested intra4x4 mode %d\n", -1);
    return fault ? AVERROR_INVALIDDATA : 0;
}

static int avc_intra_mode(void *logctx, int top, int left, int mode, int chroma)
{
    static const char *const errors[] = {
        "out of range intra chroma pred mode\n",
        "top block unavailable for requested intra mode\n",
        "left block unavailable for requested intra mode\n",
    };
    uint64_t selected, fault;
    if (!vive_avc_intra_mode(top, left, (uint32_t)mode, chroma, &selected, &fault))
        return AVERROR_INVALIDDATA;
    if (fault) {
        av_log(logctx, AV_LOG_ERROR, "%s", errors[fault - 1]);
        return AVERROR_INVALIDDATA;
    }
    return selected;
}
