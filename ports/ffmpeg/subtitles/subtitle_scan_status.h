/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SUBTITLE_SCAN_STATUS_H
#define VIVE_SUBTITLE_SCAN_STATUS_H
#include <errno.h>
#include <stdint.h>

static inline void subtitle_scan_status(uint64_t state)
{
    if (state == 1)
        errno = 0;
    else if (state == 2)
        errno = ERANGE;
}
#endif
