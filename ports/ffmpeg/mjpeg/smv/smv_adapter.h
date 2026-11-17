/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mjpeg_smv.h"

typedef struct {
    AVCodecContext *ctx;
    MJpegDecodeContext *s;
    AVPacket *packet;
    AVFrame *output;
} ViveSmvFrame;

static inline ViveSmvFrame *smv_frame(uint64_t job)
{
    return (ViveSmvFrame *)(uintptr_t)job;
}

bool ff_vive_smv_acquire(uint64_t job, uint64_t *code)
{
    ViveSmvFrame *f = smv_frame(job);
    *code = ff_decode_get_packet(f->ctx, f->packet);
    return true;
}

bool ff_vive_smv_clear_saved(uint64_t job)
{
    av_frame_unref(smv_frame(job)->s->smv_frame);
    return true;
}

bool ff_vive_smv_decode(uint64_t job, uint64_t *code, uint64_t *got)
{
    ViveSmvFrame *f = smv_frame(job);
    int picture = 0;
    *code = ff_mjpeg_decode_frame(f->ctx, f->s->smv_frame, &picture, f->packet);
    *got = picture;
    return true;
}

bool ff_vive_smv_release_packet(uint64_t job)
{
    ViveSmvFrame *f = smv_frame(job);
    f->s->smv_frame->pkt_dts = f->packet->dts;
    av_packet_unref(f->packet);
    return true;
}

bool ff_vive_smv_timing(uint64_t job, uint64_t *pts, uint64_t *duration, uint64_t *count)
{
    MJpegDecodeContext *s = smv_frame(job)->s;
    *pts = s->smv_frame->pts;
    *duration = s->smv_frame->duration;
    *count = s->smv_frames_per_jpeg;
    return true;
}

bool ff_vive_smv_set_duration(uint64_t job, uint64_t duration)
{
    smv_frame(job)->s->smv_frame->duration = duration;
    return true;
}

bool ff_vive_smv_reference(uint64_t job, uint64_t *code)
{
    ViveSmvFrame *f = smv_frame(job);
    *code = av_frame_ref(f->output, f->s->smv_frame);
    return true;
}

bool ff_vive_smv_rows(uint64_t job, uint64_t *height, uint64_t *coded, uint64_t *index)
{
    ViveSmvFrame *f = smv_frame(job);
    *height = f->ctx->height;
    *coded = f->ctx->coded_height;
    *index = f->s->smv_next_frame;
    return true;
}

bool ff_vive_smv_present(uint64_t job, uint64_t top, uint64_t bottom, uint64_t pts, uint64_t index)
{
    ViveSmvFrame *f = smv_frame(job);
    f->output->width = f->ctx->coded_width;
    f->output->height = f->ctx->coded_height;
    f->output->crop_top = top;
    f->output->crop_bottom = bottom;
    f->s->smv_frame->pts = pts;
    f->s->smv_next_frame = index;
    return true;
}

static int smvjpeg_receive_frame(AVCodecContext *ctx, AVFrame *frame)
{
    MJpegDecodeContext *s = ctx->priv_data;
    ViveSmvFrame input = { ctx, s, ctx->internal->in_pkt, frame };
    uint64_t result;
    return vive_mjpeg_smv_receive((uintptr_t)&input, s->smv_next_frame, AVERROR(EAGAIN), &result)
           ? (int)result : AVERROR_INVALIDDATA;
}
