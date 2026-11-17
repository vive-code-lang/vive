/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vp9_superframe.h>

typedef struct VP9SFSplitContext {
    AVPacket *packet;
    uint8_t spans[8 * 8];
    uint64_t count, cursor;
} VP9SFSplitContext;

typedef struct {
    AVBSFContext *ctx;
    AVPacket *source, *out;
    int error;
} SuperframeSplit;

static SuperframeSplit *split_call(uint64_t ref)
{
    return (SuperframeSplit *)(uintptr_t)ref;
}

bool ff_vive_sf_forward(uint64_t ref)
{
    SuperframeSplit *job = split_call(ref);
    av_packet_move_ref(job->out, job->source);
    return true;
}

bool ff_vive_sf_reference_frame(uint64_t ref, uint64_t offset, uint64_t size)
{
    SuperframeSplit *job = split_call(ref);
    int ret = av_packet_ref(job->out, job->source);
    if (ret < 0) {
        job->error = ret;
        return false;
    }
    job->out->data += offset;
    job->out->size = size;
    return true;
}

bool ff_vive_sf_suppress_pts(uint64_t ref)
{
    split_call(ref)->out->pts = AV_NOPTS_VALUE;
    return true;
}

bool ff_vive_sf_release_source(uint64_t ref)
{
    av_packet_unref(split_call(ref)->source);
    return true;
}

bool ff_vive_sf_reject_size(uint64_t ref, uint64_t size)
{
    SuperframeSplit *job = split_call(ref);
    av_log(job->ctx, AV_LOG_ERROR, "Invalid frame size in a superframe: %d\n", (int32_t)size);
    job->error = AVERROR(EINVAL);
    return false;
}

static int vp9_superframe_split_filter(AVBSFContext *ctx, AVPacket *out)
{
    VP9SFSplitContext *s = ctx->priv_data;
    SuperframeSplit job = { ctx, s->packet, out, AVERROR_INVALIDDATA };
    if (!s->cursor) {
        int ret = ff_bsf_get_packet_ref(ctx, s->packet);
        if (ret < 0)
            return ret;
    }
    if (vive_vp9_sf_split((uintptr_t)&job, s->packet->data, s->packet->size, s->spans,
                          sizeof(s->spans), s->count, s->cursor, &s->count, &s->cursor))
        return 0;
    av_packet_unref(out);
    av_packet_unref(s->packet);
    s->cursor = 0;
    return job.error;
}

static int vp9_superframe_split_init(AVBSFContext *ctx)
{
    VP9SFSplitContext *s = ctx->priv_data;
    s->packet = av_packet_alloc();
    return s->packet ? 0 : AVERROR(ENOMEM);
}

static void vp9_superframe_split_flush(AVBSFContext *ctx)
{
    VP9SFSplitContext *s = ctx->priv_data;
    av_packet_unref(s->packet);
    s->cursor = 0;
}

static void vp9_superframe_split_uninit(AVBSFContext *ctx)
{
    VP9SFSplitContext *s = ctx->priv_data;
    av_packet_free(&s->packet);
}
