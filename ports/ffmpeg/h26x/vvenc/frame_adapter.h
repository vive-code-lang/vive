/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvenc.h"

typedef struct ViveVVLog {
    vvencEncoder *encoder;
    const char *format;
    va_list arguments;
} ViveVVLog;

bool ff_vive_vve_library_verbosity(uint64_t handle, uint64_t *level)
{
    ViveVVLog *message = (ViveVVLog *)(uintptr_t)handle;
    vvenc_config cfg;
    vvenc_config_default(&cfg);
    vvenc_get_config(message->encoder, &cfg);
    *level = (int)cfg.m_verbosity;
    return true;
}

bool ff_vive_vve_output_log(uint64_t handle, uint64_t error)
{
    ViveVVLog *message = (ViveVVLog *)(uintptr_t)handle;
    FILE *sinks[] = { stdout, stderr };
    vfprintf(sinks[error], message->format, message->arguments);
    return true;
}

static void vvenc_log_callback(void *ctx, int level, const char *fmt, va_list args)
{
    ViveVVLog message;
    message.encoder = ctx; message.format = fmt;
    va_copy(message.arguments, args);
    av_assert0(vive_vvenc_log((uintptr_t)&message, ctx != NULL, (int64_t)level));
    va_end(message.arguments);
}

typedef struct ViveVVFrame {
    AVCodecContext *av;
    const AVFrame *frame;
    AVPacket *packet;
    int *got;
    vvencYUVBuffer yuv, *input;
} ViveVVFrame;

static av_always_inline ViveVVFrame *vve_frame_state(uint64_t ref)
{ return (ViveVVFrame *)(uintptr_t)ref; }
static av_always_inline VVenCContext *vve_encoder(ViveVVFrame *job)
{ return job->av->priv_data; }

bool ff_vive_vve_yuv(uint64_t ref, uint64_t *w, uint64_t *h, uint64_t *pts)
{
    ViveVVFrame *job = vve_frame_state(ref);
    vvenc_YUVBuffer_default(&job->yuv);
    job->input = &job->yuv;
    *w = job->frame->width; *h = job->frame->height; *pts = job->frame->pts;
    return true;
}
bool ff_vive_vve_pitch(uint64_t ref, uint64_t c, uint64_t *pitch)
{
    *pitch = (int64_t)vve_frame_state(ref)->frame->linesize[c];
    return true;
}
bool ff_vive_vve_plane(uint64_t ref, uint64_t c, uint64_t w, uint64_t h, uint64_t pitch)
{
    ViveVVFrame *job = vve_frame_state(ref);
    job->yuv.planes[c].ptr = (int16_t *)job->frame->data[c];
    job->yuv.planes[c].width = w; job->yuv.planes[c].height = h;
    job->yuv.planes[c].stride = (int32_t)pitch;
    return true;
}
bool ff_vive_vve_timestamp(uint64_t ref, uint64_t ts)
{
    ViveVVFrame *job = vve_frame_state(ref);
    job->yuv.cts = ts; job->yuv.ctsValid = true;
    return true;
}
bool ff_vive_vve_encode(uint64_t ref, uint64_t *code)
{
    ViveVVFrame *job = vve_frame_state(ref);
    VVenCContext *s = vve_encoder(job);
    *code = (int64_t)vvenc_encode(s->encoder, job->input, s->au, &s->encode_done);
    return true;
}
bool ff_vive_vve_result(uint64_t ref, uint64_t *n, uint64_t *pts, uint64_t *dts, uint64_t *key)
{
    const vvencAccessUnit *au = vve_encoder(vve_frame_state(ref))->au;
    *n = (int64_t)au->payloadUsedSize; *pts = au->ctsValid; *dts = au->dtsValid; *key = au->rap;
    return true;
}
bool ff_vive_vve_packet(uint64_t ref, uint64_t n, uint64_t *code)
{
    ViveVVFrame *job = vve_frame_state(ref);
    *code = (int64_t)ff_get_encode_buffer(job->av, job->packet, n, 0);
    return true;
}
bool ff_vive_vve_copy_packet(uint64_t ref, uint64_t n)
{
    ViveVVFrame *job = vve_frame_state(ref);
    return vive_vvenc_payload(vve_encoder(job)->au->payload, n, job->packet->data, n);
}
bool ff_vive_vve_pts(uint64_t ref)
{
    ViveVVFrame *job = vve_frame_state(ref);
    job->packet->pts = vve_encoder(job)->au->cts;
    return true;
}
bool ff_vive_vve_dts(uint64_t ref)
{
    ViveVVFrame *job = vve_frame_state(ref);
    job->packet->dts = vve_encoder(job)->au->dts;
    return true;
}
bool ff_vive_vve_emit(uint64_t ref, uint64_t key)
{
    ViveVVFrame *job = vve_frame_state(ref);
    job->packet->flags |= AV_PKT_FLAG_KEY * key; *job->got = 1;
    return true;
}
bool ff_vive_vve_close_au(uint64_t ref)
{
    VVenCContext *s = (VVenCContext *)(uintptr_t)ref;
    vvenc_accessUnit_free(s->au, true);
    return true;
}
bool ff_vive_vve_close(uint64_t ref, uint64_t *code)
{
    VVenCContext *s = (VVenCContext *)(uintptr_t)ref;
    vvenc_print_summary(s->encoder);
    *code = (int64_t)vvenc_encoder_close(s->encoder);
    return true;
}

static av_cold int vvenc_frame(AVCodecContext *av, AVPacket *pkt, const AVFrame *frame, int *got)
{
    VVenCContext *s = av->priv_data;
    ViveVVFrame job;
    uint64_t status;
    job.av = av; job.frame = frame; job.packet = pkt; job.got = got; job.input = NULL;
    av_assert0(vive_vvenc_frame((uintptr_t)&job, frame != NULL, s->encode_done, (uint32_t)AVERROR_EXTERNAL, &status));
    return (int32_t)status;
}

static av_cold int vvenc_close(AVCodecContext *av)
{
    VVenCContext *s = av->priv_data;
    uint64_t status;
    av_assert0(vive_vvenc_close((uintptr_t)s, s->au != NULL, s->encoder != NULL, (uint32_t)AVERROR_EXTERNAL, &status));
    return (int32_t)status;
}
