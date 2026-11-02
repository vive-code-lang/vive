#define VIVE_FFMPEG_HOST_HEADER <jfif_vive.h>
#define VIVE_JFIF_LOCAL "mjpeg2jpeg_adapter_exports/local.h"
/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Adapted from FFmpeg's mjpeg2jpeg.c by Adrian Daerr and Nicolas George. */
#include <limits.h>
#ifdef VIVE_JFIF_LOCAL
#include VIVE_JFIF_LOCAL
#else
#include "jfif_vive.h"
#endif

typedef struct JfifJob {
    AVBSFContext *ctx;
    AVPacket *in;
    AVPacket *out;
} JfifJob;

static JfifJob *jfif_job(uint64_t raw)
{
    return (JfifJob *)(uintptr_t)raw;
}

bool ff_vive_jfif_fetch(uint64_t raw, uint64_t *owner, uint64_t *error)
{
    JfifJob *j = jfif_job(raw);
    int rc = ff_bsf_get_packet(j->ctx, &j->in);
    if (rc < 0) {
        *error = rc;
        return false;
    }
    *owner = raw;
    return true;
}

bool ff_vive_jfif_shape(uint64_t raw, uint64_t *skip, uint64_t *size, uint64_t *reason)
{
    AVPacket *in = jfif_job(raw)->in;
    return vive_jfif_shape(in->data, in->size, skip, size, reason);
}

bool ff_vive_jfif_reserve(uint64_t raw, uint64_t size, uint64_t *owner, uint64_t *error)
{
    AVPacket *out = jfif_job(raw)->out;
    int rc = size <= INT_MAX ? av_new_packet(out, size) : AVERROR(EINVAL);
    if (rc < 0) {
        av_packet_unref(out);
        *error = rc;
        return false;
    }
    *owner = raw;
    return true;
}

bool ff_vive_jfif_write(uint64_t raw, uint64_t skip)
{
    JfifJob *j = jfif_job(raw);
    return vive_jfif_write(j->in->data, j->in->size, j->out->data, j->out->size,
                           ff_mjpeg_bits_dc_luminance + 1, 16, ff_mjpeg_bits_dc_chrominance + 1, 16,
                           ff_mjpeg_val_dc, 12, ff_mjpeg_bits_ac_luminance + 1, 16,
                           ff_mjpeg_val_ac_luminance, 162, ff_mjpeg_bits_ac_chrominance + 1, 16,
                           ff_mjpeg_val_ac_chrominance, 162, skip);
}

bool ff_vive_jfif_props(uint64_t raw, uint64_t *error)
{
    JfifJob *j = jfif_job(raw);
    int rc = av_packet_copy_props(j->out, j->in);
    if (rc < 0)
        *error = rc;
    return rc >= 0;
}

bool ff_vive_jfif_free(uint64_t raw)
{
    av_packet_free(&jfif_job(raw)->in);
    return true;
}

bool ff_vive_jfif_unref(uint64_t raw)
{
    av_packet_unref(jfif_job(raw)->out);
    return true;
}

bool ff_vive_jfif_log(uint64_t raw, uint64_t reason)
{
    av_log(jfif_job(raw)->ctx, AV_LOG_ERROR, "%s\n",
           reason == 1 ? "input is truncated" : "input is not MJPEG");
    return true;
}

static int mjpeg2jpeg_filter(AVBSFContext *ctx, AVPacket *out)
{
    JfifJob job = { .ctx = ctx, .out = out };
    uint64_t status;
    return vive_jfif_filter((uintptr_t)&job, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
