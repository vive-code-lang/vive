/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PCM_CODEC_ADAPTER_H
#define VIVE_PCM_CODEC_ADAPTER_H
#include "pcm_codec_vive.h"

static unsigned pcm_codec_kind(enum AVCodecID id)
{
    uint64_t kind;
    return vive_pcm_codec_kind((unsigned)id - AV_CODEC_ID_PCM_S16LE, &kind) ? kind : 0;
}

static int pcm_codec_open(AVCodecContext *ctx, unsigned kind, int *decode_width)
{
    static const enum AVSampleFormat formats[] = {
        AV_SAMPLE_FMT_U8, AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S16P, AV_SAMPLE_FMT_S32,
        AV_SAMPLE_FMT_S32P, AV_SAMPLE_FMT_S64, AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_DBL, AV_SAMPLE_FMT_U8P,
    };
    uint64_t format, width, bits, align, rate, frame_size, raw_bits;
    if (!vive_pcm_codec_init(kind, ctx->ch_layout.nb_channels, ctx->sample_rate,
                             &format, &width, &bits, &align, &rate, &frame_size, &raw_bits))
        return AVERROR_EXTERNAL;
    if (decode_width) {
        ctx->sample_fmt = formats[format];
        *decode_width = width;
        if (raw_bits) ctx->bits_per_raw_sample = raw_bits;
    } else {
        ctx->bits_per_coded_sample = bits;
        ctx->block_align = align;
        ctx->bit_rate = rate;
        ctx->frame_size = frame_size;
    }
    return 0;
}

typedef struct {
    AVCodecContext *ctx;
    const AVFrame *src;
    AVFrame *dst;
    AVPacket *pkt;
    int *got;
} PcmCodecJob;

static int pcm_codec_run(PcmCodecJob *job, unsigned kind)
{
    bool encode = !!job->src;
    uint64_t status;
    if (!vive_pcm_codec_frame((uintptr_t)job, kind, pcm_codec_kind(job->ctx->codec_id),
                              job->ctx->ch_layout.nb_channels,
                              encode ? job->src->nb_samples : job->pkt->size,
                              encode, &status))
        return AVERROR_EXTERNAL;
    return (int)(int64_t)status;
}

bool ff_vive_codec_alloc(uint64_t h, uint64_t samples, uint64_t bytes, uint64_t *status)
{
    PcmCodecJob *job = (void *)(uintptr_t)h;
    if (job->src)
        *status = ff_get_encode_buffer(job->ctx, job->pkt, bytes, 0);
    else {
        job->dst->nb_samples = samples;
        *status = ff_get_buffer(job->ctx, job->dst, 0);
    }
    return true;
}

bool ff_vive_codec_transfer(uint64_t h, uint64_t plane, uint64_t offset, uint64_t wire_len,
                            uint64_t native_len, uint64_t kind, uint64_t *status)
{
    PcmCodecJob *job = (void *)(uintptr_t)h;
    const AVFrame *frame = job->src ? job->src : job->dst;
    uint8_t *pcm = frame->extended_data[plane];
    AVBufferRef *ref = av_frame_get_plane_buffer(frame, plane);
    uintptr_t at = (uintptr_t)pcm;
    *status = AVERROR_INVALIDDATA;
    if (!ref || at < (uintptr_t)ref->data || at - (uintptr_t)ref->data > ref->size ||
        native_len > ref->size - (at - (uintptr_t)ref->data) ||
        offset > job->pkt->size || wire_len > job->pkt->size - offset)
        return true;
    uint8_t *wire = job->pkt->data + offset;
    uint64_t written;
    bool encode = !!job->src;
    uint64_t src_size = encode ? native_len : wire_len, dst_size = encode ? wire_len : native_len;
    *status = vive_pcm_codec_bytes(encode ? pcm : wire, src_size, encode ? wire : pcm,
                                   dst_size, kind, encode, HAVE_BIGENDIAN, &written)
              && written == dst_size ? 0 : AVERROR_EXTERNAL;
    return true;
}

bool ff_vive_codec_publish(uint64_t h)
{
    PcmCodecJob *job = (void *)(uintptr_t)h;
    *job->got = 1;
    return true;
}

bool ff_vive_codec_discard(uint64_t h)
{
    PcmCodecJob *job = (void *)(uintptr_t)h;
    if (job->src) av_packet_unref(job->pkt);
    else av_frame_unref(job->dst);
    *job->got = 0;
    return true;
}

bool ff_vive_codec_refuse(uint64_t h, uint64_t reason, uint64_t minimum, uint64_t *status)
{
    PcmCodecJob *job = (void *)(uintptr_t)h;
    *status = AVERROR(EINVAL);
    switch (reason) {
    case 1: av_log(job->ctx, AV_LOG_ERROR, "Invalid number of channels\n"); break;
    case 2: av_log(job->ctx, AV_LOG_ERROR, "codec ids mismatch\n"); break;
    case 3:
        av_log(job->ctx, AV_LOG_ERROR,
               "Invalid PCM packet, data has size %d but at least a size of %d was expected\n",
               job->pkt->size, (int)minimum);
        *status = AVERROR_INVALIDDATA;
        break;
    }
    return true;
}
#endif
