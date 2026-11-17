/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "vive_errors.h"
#include "vive_error_catalog.h"

bool ff_vive_error_system(uint64_t code, uint8_t *dst, size_t room, uint64_t *status)
{
#if HAVE_STRERROR_R
    *status = (int64_t)AVERROR(strerror_r(AVUNERROR((unsigned)code), (char *)dst, room));
#else
    *status = UINT64_MAX;
#endif
    return true;
}

int av_strerror(int code, char *dst, size_t room)
{
    uint8_t scratch[AV_ERROR_MAX_STRING_SIZE];
    uint64_t status;
    av_assert0(vive_averror_render((uint32_t)code, HAVE_BIGENDIAN,
                                   (const uint8_t *)error_entries, sizeof(error_entries),
                                   (const uint8_t *)error_messages, sizeof(error_messages),
                                   (uint8_t *)dst, room, scratch, sizeof(scratch), &status));
    return (int)status;
}
