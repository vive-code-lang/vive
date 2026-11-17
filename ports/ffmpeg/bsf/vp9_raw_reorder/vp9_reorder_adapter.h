/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_REORDER_ADAPTER_H
#define VIVE_VP9_REORDER_ADAPTER_H

#ifdef VIVE_VP9_REORDER_LOCAL
#include VIVE_VP9_REORDER_LOCAL
#else
#include "vp9_reorder_vive.h"
#endif

typedef struct {
    AVPacket *packet;
    uint64_t sequence, pts, output, display, slots, profile, refresh;
} ReorderFrame;

typedef struct {
    uint8_t queue[(2 + 8) * sizeof(uint64_t)];
} VP9RawReorderContext;

typedef struct {
    AVBSFContext *ctx;
    AVPacket *out, *input;
    int error;
} ReorderCall;

static ReorderCall *reorder_call(uint64_t ref) { return (ReorderCall *)(uintptr_t)ref; }
static ReorderFrame *reorder_frame(uint64_t ref) { return (ReorderFrame *)(uintptr_t)ref; }

bool ff_vp9_order_fetch(uint64_t ref, uint64_t sequence, uint64_t *frame, uint64_t *next, uint64_t *status)
{
    ReorderCall *job = reorder_call(ref);
    int rc = ff_bsf_get_packet(job->ctx, &job->input);
    if (rc < 0) {
        job->error = rc;
        *status = rc == AVERROR_EOF ? 2 : 3;
        *frame = 0;
        *next = sequence;
        return true;
    }
    bool ok = vive_vp9_reorder_admit(ref, job->input->data, job->input->size, sequence,
                                     job->input->pts, frame, next, status);
    av_packet_free(&job->input);
    return ok;
}

bool ff_vp9_order_allocate(uint64_t ref, uint64_t *handle)
{
    ReorderCall *job = reorder_call(ref);
    ReorderFrame *frame = av_mallocz(sizeof(*frame));
    *handle = (uintptr_t)frame;
    if (!frame) {
        job->error = AVERROR(ENOMEM);
        return true;
    }
    frame->packet = job->input;
    job->input = NULL;
    return true;
}

bool ff_vp9_order_initialize(uint64_t ref, uint64_t sequence, uint64_t pts, uint64_t output,
                             uint64_t display, uint64_t profile, uint64_t refresh)
{
    ReorderFrame *f = reorder_frame(ref);
    f->sequence = sequence;
    f->pts = pts;
    f->output = output;
    f->display = display;
    f->profile = profile;
    f->refresh = refresh;
    return true;
}

bool ff_vp9_order_facts(uint64_t ref, uint64_t *sequence, uint64_t *pts, uint64_t *output,
                        uint64_t *display, uint64_t *slots, uint64_t *refresh)
{
    ReorderFrame *f = reorder_frame(ref);
    *sequence = f->sequence;
    *pts = f->pts;
    *output = f->output;
    *display = f->display;
    *slots = f->slots;
    *refresh = f->refresh;
    return true;
}

bool ff_vp9_order_update(uint64_t ref, uint64_t output, uint64_t display, uint64_t slots)
{
    ReorderFrame *f = reorder_frame(ref);
    f->output = output;
    f->display = display;
    f->slots = slots;
    return true;
}

bool ff_vp9_order_free(uint64_t ref)
{
    ReorderFrame *f = reorder_frame(ref);
    av_packet_free(&f->packet);
    av_free(f);
    return true;
}

bool ff_vp9_order_forward(uint64_t ref, uint64_t frame, uint64_t decode_only)
{
    AVPacket *out = reorder_call(ref)->out;
    av_packet_move_ref(out, reorder_frame(frame)->packet);
    if (decode_only)
        out->pts = out->dts;
    return true;
}

bool ff_vp9_order_show(uint64_t ref, uint64_t frame, uint64_t slot)
{
    ReorderCall *job = reorder_call(ref);
    ReorderFrame *f = reorder_frame(frame);
    av_log(job->ctx, AV_LOG_DEBUG, "Display frame %"PRId64" (%"PRId64")"
           " from slot %d.\n", (int64_t)f->sequence, (int64_t)f->pts, (int)slot);
    int rc = av_new_packet(job->out, 2);
    if (rc < 0) {
        job->error = rc;
        return false;
    }
    av_assert0(vive_vp9_reorder_show(job->out->data, job->out->size, f->profile, slot));
    job->out->pts = job->out->dts = f->pts;
    return true;
}

bool ff_vp9_order_log_input(uint64_t ref, uint64_t frame, uint64_t existing,
                            uint64_t slot, uint64_t kind, uint64_t shown)
{
    ReorderCall *job = reorder_call(ref);
    ReorderFrame *f = reorder_frame(frame);
    if (existing)
        av_log(job->ctx, AV_LOG_DEBUG, "Show frame %"PRId64" (%"PRId64"): show %u.\n",
               (int64_t)f->sequence, (int64_t)f->pts, (unsigned)slot);
    else
        av_log(job->ctx, AV_LOG_DEBUG, "New frame %"PRId64" (%"PRId64"): type %u show %u refresh %02x.\n",
               (int64_t)f->sequence, (int64_t)f->pts, (unsigned)kind, (unsigned)shown, (unsigned)f->refresh);
    return true;
}

bool ff_vp9_order_log_output(uint64_t ref, uint64_t frame, uint64_t action)
{
    static const char *const names[] = {
        "Output and display frame %"PRId64" (%"PRId64") in order.\n",
        "Output frame %"PRId64" (%"PRId64") for later display.\n",
        "Output unshown frame %"PRId64" (%"PRId64") to keep order.\n",
    };
    ReorderFrame *f = reorder_frame(frame);
    av_log(reorder_call(ref)->ctx, AV_LOG_DEBUG, names[action], (int64_t)f->sequence, (int64_t)f->pts);
    return true;
}

bool ff_vp9_order_reject(uint64_t ref, uint64_t reason, uint64_t detail)
{
    ReorderCall *job = reorder_call(ref);
    switch (reason) {
    case 1:
        break;
    case 2:
        av_log(job->ctx, AV_LOG_ERROR, "Input in superframes is not supported.\n");
        job->error = AVERROR(ENOSYS);
        return true;
    case 3:
        av_log(job->ctx, AV_LOG_ERROR, "Invalid frame marker: %u.\n", (unsigned)detail);
        break;
    case 4:
        av_log(job->ctx, AV_LOG_ERROR, "Profile reserved_zero bit set: unsupported profile or invalid bitstream.\n");
        break;
    case 5:
        av_log(job->ctx, AV_LOG_ERROR, "Invalid frame sync code: %06x.\n", (unsigned)detail);
        break;
    case 7:
        av_log(job->ctx, AV_LOG_ERROR, "Attempting to display frame which is no longer available?\n");
        break;
    case 8:
        av_log(job->ctx, AV_LOG_ERROR, "Failed to create output overwriting slot %d: %d.\n",
               (int)detail, job->error);
        break;
    case 9:
        av_log(job->ctx, AV_LOG_ERROR, "Failed to create output for transient frame.\n");
        break;
    }
    job->error = AVERROR_INVALIDDATA;
    if (reason >= 3 && reason <= 6)
        av_log(job->ctx, AV_LOG_ERROR, "Failed to parse input frame: %d.\n", job->error);
    return true;
}

static int vp9_raw_reorder_filter(AVBSFContext *ctx, AVPacket *out)
{
    VP9RawReorderContext *s = ctx->priv_data;
    ReorderCall job = { ctx, out, NULL, AVERROR_INVALIDDATA };
    uint64_t status;
    if (!vive_vp9_reorder_filter((uintptr_t)&job, s->queue, sizeof(s->queue), &status))
        return job.error;
    switch (status) {
    case 0: return 0;
    case 1: return AVERROR(EAGAIN);
    case 2: return AVERROR_EOF;
    default: return job.error;
    }
}

static void vp9_raw_reorder_flush_close(AVBSFContext *ctx)
{
    VP9RawReorderContext *s = ctx->priv_data;
    av_assert0(vive_vp9_reorder_flush(s->queue, sizeof(s->queue)));
}
#endif
