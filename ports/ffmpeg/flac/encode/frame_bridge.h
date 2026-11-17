/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg FLAC encoder, Copyright (c) 2006 Justin Ruggles. */
#ifndef VIVE_FLAC_ENCODE_FRAME_BRIDGE_H
#define VIVE_FLAC_ENCODE_FRAME_BRIDGE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_flac_enc_planes(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                          uint64_t, uint64_t *);
bool vive_flac_enc_measure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *);
bool vive_flac_enc_serialize(uint64_t, uint8_t *, size_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_flac_enc_digest(const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                          uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_flac_unpack_plane(uint64_t, uint64_t, const uint8_t *, size_t,
                               uint64_t, uint64_t);
bool ff_vive_flac_stereo_planes(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_flac_trim_plane(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_flac_set_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_flac_model_plane(uint64_t, uint64_t, uint64_t *);
bool ff_vive_flac_write_plane(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_flac_enc_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_flac_frame_prepare(uint64_t, uint64_t, uint64_t *);
bool ff_vive_flac_frame_model(uint64_t, uint64_t, uint64_t *);
bool ff_vive_flac_frame_reserve(uint64_t, uint64_t, uint64_t *);
bool ff_vive_flac_frame_write(uint64_t, uint64_t *);
bool ff_vive_flac_frame_account(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_flac_frame_clock(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_flac_frame_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_flac_frame_finish_digest(uint64_t, uint64_t);
bool ff_vive_flac_frame_attach(uint64_t, uint64_t *);
bool ff_vive_flac_frame_publish_metadata(uint64_t);
bool ff_vive_flac_frame_report(uint64_t, uint64_t);
#endif

/* Include the implementation in flacenc.c after its private codec stages. */
#ifdef VIVE_FLAC_ENCODE_FRAME_IMPLEMENTATION
typedef struct FFViveFlacFrameJob {
    FlacEncodeContext *s;
    AVPacket *pkt;
    const AVFrame *frame;
} FFViveFlacFrameJob;

static FFViveFlacFrameJob *ff_vive_flac_job(uint64_t raw)
{
    return (FFViveFlacFrameJob *)(uintptr_t)raw;
}

bool ff_vive_flac_frame_prepare(uint64_t raw, uint64_t bound, uint64_t *result)
{
    FFViveFlacFrameJob *job = ff_vive_flac_job(raw);
    job->s->max_framesize = bound;
    init_frame(job->s, job->frame->nb_samples);
    *result = vive_flac_prepare(job->s, job->frame);
    return true;
}

bool ff_vive_flac_frame_model(uint64_t raw, uint64_t verbatim, uint64_t *result)
{
    FlacEncodeContext *s = ff_vive_flac_job(raw)->s;
    s->frame.verbatim_only = verbatim;
    *result = encode_frame(s);
    return true;
}

bool ff_vive_flac_frame_reserve(uint64_t raw, uint64_t size, uint64_t *result)
{
    FFViveFlacFrameJob *job = ff_vive_flac_job(raw);
    *result = ff_get_encode_buffer(job->s->avctx, job->pkt, size, 0);
    return true;
}

bool ff_vive_flac_frame_write(uint64_t raw, uint64_t *result)
{
    FFViveFlacFrameJob *job = ff_vive_flac_job(raw);
    *result = write_frame(job->s, job->pkt);
    return true;
}

bool ff_vive_flac_frame_account(uint64_t raw, uint64_t number, uint64_t total,
                                uint64_t *result)
{
    FFViveFlacFrameJob *job = ff_vive_flac_job(raw);
    job->s->frame_count = number;
    job->s->sample_count = total;
    *result = update_md5_sum(job->s, job->frame->data[0]);
    return true;
}

bool ff_vive_flac_frame_clock(uint64_t raw, uint64_t *pts, uint64_t *duration)
{
    FFViveFlacFrameJob *job = ff_vive_flac_job(raw);
    *pts = job->frame->pts;
    *duration = ff_samples_to_time_base(job->s->avctx, job->frame->nb_samples);
    return true;
}

bool ff_vive_flac_frame_publish(uint64_t raw, uint64_t size, uint64_t smallest,
                                uint64_t largest, uint64_t next)
{
    FFViveFlacFrameJob *job = ff_vive_flac_job(raw);
    job->s->min_framesize = smallest;
    job->s->max_encoded_framesize = largest;
    job->s->next_pts = next;
    av_shrink_packet(job->pkt, size);
    return true;
}

bool ff_vive_flac_frame_finish_digest(uint64_t raw, uint64_t largest)
{
    FlacEncodeContext *s = ff_vive_flac_job(raw)->s;
    s->max_framesize = largest;
    av_md5_final(s->md5ctx, s->md5sum);
    write_streaminfo(s, s->avctx->extradata);
    return true;
}

bool ff_vive_flac_frame_attach(uint64_t raw, uint64_t *result)
{
    FFViveFlacFrameJob *job = ff_vive_flac_job(raw);
    AVCodecContext *ctx = job->s->avctx;
    uint8_t *data = av_packet_new_side_data(job->pkt, AV_PKT_DATA_NEW_EXTRADATA,
                                             ctx->extradata_size);
    if (data)
        memcpy(data, ctx->extradata, ctx->extradata_size);
    *result = data ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_flac_frame_publish_metadata(uint64_t raw)
{
    FFViveFlacFrameJob *job = ff_vive_flac_job(raw);
    job->pkt->pts = job->s->next_pts;
    job->s->flushed = 1;
    return true;
}

bool ff_vive_flac_frame_report(uint64_t raw, uint64_t checksum)
{
    FlacEncodeContext *s = ff_vive_flac_job(raw)->s;
    av_log(s->avctx, AV_LOG_ERROR, "%s\n",
           checksum ? "Error updating MD5 checksum" : "Bad frame count");
    return true;
}

static int flac_encode_frame(AVCodecContext *ctx, AVPacket *packet,
                             const AVFrame *frame, int *got)
{
    FFViveFlacFrameJob job = { ctx->priv_data, packet, frame };
    FlacEncodeContext *s = job.s;
    uint64_t status, emit;
    if (!vive_flac_enc_packet((uintptr_t)&job, !!frame, frame ? frame->nb_samples : 0,
                              s->frame.blocksize, s->max_framesize, s->channels,
                              ctx->bits_per_raw_sample, s->frame_count, s->sample_count,
                              s->min_framesize, s->max_encoded_framesize, s->flushed,
                              &status, &emit))
        return AVERROR_INVALIDDATA;
    if (emit)
        *got = 1;
    return (int)status;
}
#endif
