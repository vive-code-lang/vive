/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after mp_decode_frame and mp_flush in each numeric specialization. */
#include "vive_mpa_packet_host.h"
#include "vive_mpa_header_fields.h"

typedef struct MP3On4DecodeContext {
    MPADecodeContext *members;   /* one zeroed allocation, one history per member */
    unsigned frames, routes, syncword;
} MP3On4DecodeContext;

typedef struct AduJob {
    ViveMpaPacketHost host;
    AVCodecContext *avctx;
    AVFrame *frame;
    MP3On4DecodeContext *group;
} AduJob;

static void adu_report(ViveMpaPacketHost *host, unsigned reason, int detail)
{
    static const char *const messages[] = {
        "Codec extradata missing or too short.\n", "Invalid channel config number.\n",
        "Invalid chan_config %d\n", "Invalid sample rate %d\n", "Packet is too small\n",
        "Invalid frame header\n", "Error while decoding MPEG audio frame.\n",
        "Frame size smaller than header size\n", "Bad header, discard block\n",
        "frame channel count exceeds codec channel count\n", "failed to decode channel %d\n",
        "failed to decode all channels\n",
    };
    av_log(((AduJob *)host)->avctx, AV_LOG_ERROR, messages[reason], detail);
}

static int adu_start(ViveMpaPacketHost *host, unsigned count, unsigned mask,
                     unsigned routes, unsigned sync)
{
    AduJob *job = (AduJob *)host;
    MP3On4DecodeContext *s = job->group;
    int ret;

    s->frames = count;
    s->routes = routes;
    s->syncword = sync;
    av_channel_layout_uninit(&job->avctx->ch_layout);
    av_channel_layout_from_mask(&job->avctx->ch_layout, mask);
    s->members = av_calloc(count, sizeof(*s->members));
    if (!s->members)
        return AVERROR(ENOMEM);
    ret = decode_ctx_init(job->avctx, s->members);
    if (ret >= 0)
        s->members->adu_mode = 1;
    return ret;
}

static void adu_clone(ViveMpaPacketHost *host, unsigned index)
{
    AduJob *job = (AduJob *)host;
    MPADecodeContext *first = job->group->members, *m = first + index;
    m->adu_mode = 1;
    m->avctx = job->avctx;
    m->mpadsp = first->mpadsp;
#if USE_FLOATS
    m->butterflies_float = first->butterflies_float;
#endif
}

static void adu_flush(ViveMpaPacketHost *host, unsigned index)
{
    mp_flush(((AduJob *)host)->group->members + index);
}

static int adu_output(ViveMpaPacketHost *host, unsigned samples)
{
    AduJob *job = (AduJob *)host;
    job->frame->nb_samples = samples;
    return ff_get_buffer(job->avctx, job->frame, 0);
}

static MPADecodeContext *adu_member(AduJob *job, unsigned i)
{
    return job->group ? job->group->members + i : job->avctx->priv_data;
}

static int adu_bind(ViveMpaPacketHost *host, unsigned i, unsigned cap, unsigned nominal,
                    const uint8_t *fields)
{
    AduJob *job = (AduJob *)host;
    MPADecodeContext *m = adu_member(job, i);
    vive_mpa_assign_header((MPADecodeHeader *)m, (const ViveMpaFields *)fields, nominal);
    if (!job->group) {
        job->avctx->sample_rate = m->sample_rate;
        av_channel_layout_uninit(&job->avctx->ch_layout);
        av_channel_layout_default(&job->avctx->ch_layout, m->nb_channels);
        if (!job->avctx->bit_rate)
            job->avctx->bit_rate = m->bit_rate;
        m->frame_size = cap;
        m->frame = job->frame;
    }
    return m->bit_rate;
}

static int adu_decode(ViveMpaPacketHost *host, unsigned i, unsigned first, unsigned channels,
                      const uint8_t *data, size_t size)
{
    AduJob *job = (AduJob *)host;
    MPADecodeContext *m = adu_member(job, i);
    OUT_INT *planes[2];
    if (!job->group)
        return mp_decode_frame(m, NULL, data, size);
    planes[0] = (OUT_INT *)job->frame->extended_data[first];
    if (channels == 2)
        planes[1] = (OUT_INT *)job->frame->extended_data[first + 1];
    return mp_decode_frame(m, planes, data, size);
}

static void adu_silence(ViveMpaPacketHost *host, unsigned first, unsigned channels, unsigned samples)
{
    AduJob *job = (AduJob *)host;
    av_samples_set_silence(job->frame->extended_data + first, 0, samples,
                           channels, job->avctx->sample_fmt);
}

static void adu_bitrate(ViveMpaPacketHost *host, uint64_t value)
{
    ((AduJob *)host)->avctx->bit_rate = value;
}

static const ViveAduOps adu_ops = {
    { adu_report, adu_bind, adu_decode }, adu_start, adu_clone, adu_flush,
    adu_output, adu_silence, adu_bitrate,
};

static int decode_frame_adu(AVCodecContext *avctx, AVFrame *frame, int *got, AVPacket *packet)
{
    AduJob job = { { &adu_ops.packet }, avctx, frame, NULL };
    ViveMpaFields fields;
    uint64_t rc;
    if (!vive_mpa_adu_single((uintptr_t)&job, packet->data, packet->size,
                             (uint8_t *)&fields, sizeof(fields), &rc))
        return AVERROR_EXTERNAL;
    if ((int64_t)rc >= 0)
        *got = 1;
    return (int)rc;
}

static av_cold int decode_init_mp3on4(AVCodecContext *avctx)
{
    AduJob job = { { &adu_ops.packet }, avctx, NULL, avctx->priv_data };
    uint64_t rc;
    return vive_mpa_adu_open((uintptr_t)&job, avctx->extradata,
                             avctx->extradata ? avctx->extradata_size : 0, &rc)
         ? (int)rc : AVERROR_EXTERNAL;
}

static av_cold int decode_close_mp3on4(AVCodecContext *avctx)
{
    MP3On4DecodeContext *s = avctx->priv_data;
    av_freep(&s->members);
    return 0;
}

static av_cold void flush_mp3on4(AVCodecContext *avctx)
{
    AduJob job = { { &adu_ops.packet }, avctx, NULL, avctx->priv_data };
    vive_mpa_adu_flush((uintptr_t)&job, job.group->frames);
}

static int decode_frame_mp3on4(AVCodecContext *avctx, AVFrame *frame, int *got, AVPacket *packet)
{
    AduJob job = { { &adu_ops.packet }, avctx, frame, avctx->priv_data };
    MP3On4DecodeContext *s = job.group;
    ViveMpaFields fields;
    uint64_t rc, rate, samples;
    if (!vive_mpa_adu_group((uintptr_t)&job, packet->data, packet->size,
                            (uint8_t *)&fields, sizeof(fields), s->frames, s->routes,
                            s->syncword, avctx->ch_layout.nb_channels, sizeof(OUT_INT),
                            &rc, &rate, &samples))
        return AVERROR_EXTERNAL;
    if ((int64_t)rc >= 0) {
        avctx->sample_rate = rate;
        frame->nb_samples = samples;
        *got = 1;
    }
    return (int)rc;
}
