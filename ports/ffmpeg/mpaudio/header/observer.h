/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_HEADER_OBSERVER_H
#define VIVE_MPA_HEADER_OBSERVER_H
#include <stdint.h>
#ifdef DEBUG
#include "libavutil/log.h"
static inline void vive_mpa_debug_header(uint64_t fragment, uint64_t first, uint64_t second, uint64_t third)
{
    static const char *const tags[] = { NULL, "ms-", "i-", "stereo", "mono", "\n" };
    if (!fragment)
        av_log(NULL, AV_LOG_DEBUG, "layer%d, %d Hz, %d kbits/s, ", (int)first, (int)second, (int)third);
    else
        av_log(NULL, AV_LOG_DEBUG, tags[fragment], 0);
}
#define VIVE_MPA_HEADER_OBSERVER ((uintptr_t)vive_mpa_debug_header)
#else
#define VIVE_MPA_HEADER_OBSERVER 0
#endif
#endif
