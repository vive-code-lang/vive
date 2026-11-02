#define VIVE_FFMPEG_HOST_HEADER <jpegls_context_vive.h>
#define VIVE_JPEGLS_CONTEXT_LOCAL "jpegls_context_adapter_exports/local.h"
/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_JPEGLS_CONTEXT_LOCAL
#include VIVE_JPEGLS_CONTEXT_LOCAL
#else
#include "jpegls_context_vive.h"
#endif
#include "libavutil/avassert.h"

static inline void ff_jpegls_downscale_state(JLSState *s, int q)
{
    av_assert0(vive_jls_downscale((uint8_t *)s->A, sizeof(s->A), (uint8_t *)s->B, sizeof(s->B),
                                  (uint8_t *)s->N, sizeof(s->N), q, s->reset, HAVE_BIGENDIAN));
}

static inline int ff_jpegls_update_state_regular(JLSState *s, int q, int error)
{
    uint64_t scaled;
    if (!vive_jls_regular((uint8_t *)s->A, sizeof(s->A), (uint8_t *)s->B, sizeof(s->B),
                          (uint8_t *)s->C, sizeof(s->C), (uint8_t *)s->N, sizeof(s->N),
                          q, s->reset, s->twonear, (uint64_t)(int64_t)error, HAVE_BIGENDIAN, &scaled))
        return -0x10000;
    return (int32_t)scaled;
}
