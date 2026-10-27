/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Adapted from FFmpeg's mjpega_dump_header.c, Copyright (c) 2006 Baptiste Coudurier. */
#include <limits.h>
#ifdef VIVE_MJPEGA_LOCAL
#include VIVE_MJPEGA_LOCAL
#else
#include "mjpega_vive.h"
#endif

typedef struct MjpegaJob {
    AVBSFContext *ctx;
    AVPacket *in;
    AVPacket *out;
} MjpegaJob;

static MjpegaJob *mja_job(uint64_t raw)
{
    return (MjpegaJob *)(uintptr_t)raw;
}

bool ff_vive_mja_receive(uint64_t job, uint64_t *raw, uint64_t *length, uint64_t *status)
{
    MjpegaJob *j = mja_job(job);
    int rc = ff_bsf_get_packet(j->ctx, &j->in);
    if (rc < 0) {
        *status = rc;
        return false;
    }
    *raw = job;
    *length = j->in->size;
    return true;
}

bool ff_vive_mja_allocate(uint64_t job, uint64_t size, uint64_t *raw)
{
    MjpegaJob *j = mja_job(job);
    if (size > INT_MAX || av_new_packet(j->out, size) < 0) {
        av_packet_unref(j->out);
        return false;
    }
    *raw = job;
    return true;
}

bool ff_vive_mja_properties(uint64_t raw)
{
    MjpegaJob *j = mja_job(raw);
    return av_packet_copy_props(j->out, j->in) >= 0;
}

bool ff_vive_mja_plan(uint64_t raw, uint64_t *action, uint64_t *quant, uint64_t *huff,
                      uint64_t *frame, uint64_t *scan, uint64_t *data)
{
    AVPacket *in = mja_job(raw)->in;
    return vive_mjpega_plan(in->data, in->size, action, quant, huff, frame, scan, data);
}

bool ff_vive_mja_render(uint64_t raw, uint64_t quant, uint64_t huff, uint64_t frame,
                        uint64_t scan, uint64_t data)
{
    MjpegaJob *j = mja_job(raw);
    return vive_mjpega_write(j->in->data, j->in->size, j->out->data, j->out->size,
                             quant, huff, frame, scan, data);
}

bool ff_vive_mja_free_input(uint64_t raw)
{
    av_packet_free(&mja_job(raw)->in);
    return true;
}

bool ff_vive_mja_unref_output(uint64_t raw)
{
    av_packet_unref(mja_job(raw)->out);
    return true;
}

bool ff_vive_mja_move_input(uint64_t raw)
{
    MjpegaJob *j = mja_job(raw);
    av_packet_move_ref(j->out, j->in);
    av_packet_free(&j->in);
    return true;
}

bool ff_vive_mja_notice(uint64_t raw, uint64_t existing)
{
    av_log(mja_job(raw)->ctx, AV_LOG_ERROR, "%s\n",
           existing ? "bitstream already formatted" : "could not find SOS marker in bitstream");
    return true;
}

static int mjpega_dump_header(AVBSFContext *ctx, AVPacket *out)
{
    MjpegaJob job = { .ctx = ctx, .out = out };
    uint64_t status;
    return vive_mjpega_filter((uintptr_t)&job, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
