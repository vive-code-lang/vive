/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Adapted from FFmpeg's mpeg4_unpack_bframes.c, Copyright (c) 2015 Andreas Cadhalpun. */
#ifdef VIVE_MPEG4_UNPACK_LOCAL
#include VIVE_MPEG4_UNPACK_LOCAL
#else
#include "unpack_vive.h"
#endif

typedef struct UnpackJob {
    AVBSFContext *ctx;
    AVPacket *pkt;
} UnpackJob;

static UnpackJob *unpack_job(uint64_t job)
{
    return (UnpackJob *)(uintptr_t)job;
}

bool ff_vive_unpack_take(uint64_t job, uint64_t *raw)
{
    UnpackBFramesBSFContext *s = unpack_job(job)->ctx->priv_data;
    if (!s->b_frame_ref)
        return false;
    *raw = (uintptr_t)s->b_frame_ref;
    s->b_frame_ref = NULL;
    return true;
}

bool ff_vive_unpack_store(uint64_t job, uint64_t raw)
{
    UnpackBFramesBSFContext *s = unpack_job(job)->ctx->priv_data;
    s->b_frame_ref = (AVBufferRef *)(uintptr_t)raw;
    return true;
}

bool ff_vive_unpack_release(uint64_t raw)
{
    AVBufferRef *ref = (AVBufferRef *)(uintptr_t)raw;
    av_buffer_unref(&ref);
    return true;
}

bool ff_vive_unpack_tail(uint64_t job, uint64_t at, uint64_t *raw, uint64_t *error)
{
    AVPacket *pkt = unpack_job(job)->pkt;
    AVBufferRef *ref = av_buffer_ref(pkt->buf);
    if (!ref) {
        *error = AVERROR(ENOMEM);
        return false;
    }
    ref->data = pkt->data + at;
    ref->size = pkt->size - at;
    *raw = (uintptr_t)ref;
    return true;
}

bool ff_vive_unpack_exchange(uint64_t job, uint64_t raw, uint64_t *next, uint64_t *size)
{
    AVPacket *pkt = unpack_job(job)->pkt;
    AVBufferRef *incoming = pkt->buf;
    AVBufferRef *saved = (AVBufferRef *)(uintptr_t)raw;
    incoming->data = pkt->data;
    incoming->size = pkt->size;
    pkt->buf = saved;
    pkt->data = saved->data;
    pkt->size = saved->size;
    *next = (uintptr_t)incoming;
    *size = incoming->size;
    return true;
}

bool ff_vive_unpack_truncate(uint64_t job, uint64_t at)
{
    unpack_job(job)->pkt->size = at;
    return true;
}

bool ff_vive_unpack_writable(uint64_t job, uint64_t at, uint64_t *error)
{
    UnpackJob *j = unpack_job(job);
    int rc = av_packet_make_writable(j->pkt);
    if (rc < 0) {
        *error = rc;
        return false;
    }
    av_log(j->ctx, AV_LOG_DEBUG, "Updating DivX userdata (remove trailing 'p').\n");
    if (vive_unpack_clear_marker(j->pkt->data, j->pkt->size, at))
        return true;
    *error = AVERROR_BUG;
    return false;
}

bool ff_vive_unpack_notice(uint64_t job, uint64_t event, uint64_t count)
{
    AVBSFContext *ctx = unpack_job(job)->ctx;
    if (event == 0)
        av_log(ctx, AV_LOG_WARNING, "Missing one N-VOP packet, discarding one B-frame.\n");
    else if (event == 1)
        av_log(ctx, AV_LOG_WARNING, "Found %d VOP headers in one packet, only unpacking one.\n", (int)count);
    else
        av_log(ctx, AV_LOG_DEBUG, "Skipping N-VOP.\n");
    return true;
}

static int mpeg4_unpack_bframes_init(AVBSFContext *ctx)
{
    AVCodecParameters *in = ctx->par_in;
    uint64_t marker, count, second;
    if (!in->extradata)
        return 0;
    if (!vive_unpack_scan(in->extradata, in->extradata_size, &marker, &count, &second))
        return AVERROR_BUG;
    if (marker < in->extradata_size) {
        av_log(ctx, AV_LOG_DEBUG, "Updating DivX userdata (remove trailing 'p') in extradata.\n");
        if (!vive_unpack_clear_marker(ctx->par_out->extradata, ctx->par_out->extradata_size, marker))
            return AVERROR_BUG;
    }
    return 0;
}

static int mpeg4_unpack_bframes_filter(AVBSFContext *ctx, AVPacket *pkt)
{
    UnpackJob job = { ctx, pkt };
    uint64_t marker, count, second, status;
    int ret = ff_bsf_get_packet_ref(ctx, pkt);
    if (ret < 0)
        return ret;
    if (vive_unpack_scan(pkt->data, pkt->size, &marker, &count, &second)) {
        av_log(ctx, AV_LOG_DEBUG, "Found %d VOP startcode(s) in this packet.\n", (int)count);
        ret = vive_unpack_packet((uintptr_t)&job, pkt->size, marker, count, second, &status)
            ? (int)(int64_t)status : AVERROR_BUG;
    } else {
        ret = AVERROR_BUG;
    }
    if (ret < 0)
        av_packet_unref(pkt);
    return ret;
}

static void mpeg4_unpack_bframes_close_flush(AVBSFContext *ctx)
{
    UnpackJob job = { ctx, NULL };
    vive_unpack_flush((uintptr_t)&job);
}
