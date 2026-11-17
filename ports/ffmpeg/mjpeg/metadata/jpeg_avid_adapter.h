/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "jpeg_meta_vive.h"

typedef struct ViveJPEGMarker {
    MJpegDecodeContext *s;
    const uint8_t *base;
    char *comment;
} ViveJPEGMarker;

static inline ViveJPEGMarker *jmeta(uint64_t handle)
{
    return (ViveJPEGMarker *)(uintptr_t)handle;
}

bool ff_vive_jmeta_polarity(uint64_t job, uint64_t field)
{
    jmeta(job)->s->interlace_polarity = field;
    return true;
}

bool ff_vive_jmeta_avid_note(uint64_t job, uint64_t size, uint64_t value)
{
    av_log(jmeta(job)->s->avctx, AV_LOG_INFO, "AVID: len:%d %d\n", (int)size, (int)value);
    return true;
}

static void parse_avid(MJpegDecodeContext *s, uint8_t *buf, int len)
{
    ViveJPEGMarker job = {s, buf, NULL};
    vive_mjpeg_meta_avid(buf, len, (uintptr_t)&job, 0, !!(s->avctx->debug & FF_DEBUG_PICT_INFO));
}
