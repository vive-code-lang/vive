/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg DST codec, copyright 2014 Peter Ross. */
#include "dst_exports.h"

typedef struct DSTContext {
    uint8_t maps[3][6];
    uint8_t sets[6][516], probs[6][516];
    uint8_t filter[6][16][256][2], history[6][16];
    DSDContext dsd[6];
} DSTContext;

typedef struct DSTJob {
    AVCodecContext *codec;
    AVFrame *frame;
    const AVPacket *packet;
    int *got;
} DSTJob;

static inline DSTJob *dst_job(uint64_t handle)
{
    return (DSTJob *)(uintptr_t)handle;
}

bool ff_vive_dst_note(uint64_t handle, uint64_t reason)
{
    static const char *const message[] = {
        "Not Same Segmentation", "Not Same Segmentation For All Channels",
        "Not End Of Channel Segmentation", "Not Same Mapping"
    };
    AVCodecContext *codec = dst_job(handle)->codec;
    if (reason)
        avpriv_request_sample(codec, "%s", message[reason - 1]);
    else
        avpriv_request_sample(codec, "Channel count %d", codec->ch_layout.nb_channels);
    return true;
}

bool ff_vive_dst_format(uint64_t handle)
{
    dst_job(handle)->codec->sample_fmt = AV_SAMPLE_FMT_FLT;
    return true;
}

bool ff_vive_dst_prime(uint64_t handle, uint64_t channel)
{
    DSTContext *state = dst_job(handle)->codec->priv_data;
    memset(state->dsd[channel].buf, 0x69, sizeof(state->dsd[channel].buf));
    return true;
}

bool ff_vive_dst_init(uint64_t handle)
{
    ff_init_dsd_data();
    return true;
}

bool ff_vive_dst_buffer(uint64_t handle, uint64_t samples, uint64_t *status)
{
    DSTJob *job = dst_job(handle);
    job->frame->nb_samples = (int)samples;
    *status = (int64_t)ff_get_buffer(job->codec, job->frame, 0);
    return true;
}

bool ff_vive_dst_unpack(uint64_t handle, uint64_t size, uint64_t count,
                        uint64_t channels, uint64_t *status)
{
    DSTJob *j = dst_job(handle);
    DSTContext *s = j->codec->priv_data;
    size_t bytes = (size_t)j->frame->nb_samples * channels * sizeof(float);
    if (!vive_dst_payload(handle, j->packet->data, size + AV_INPUT_BUFFER_PADDING_SIZE,
                          j->frame->data[0], bytes,
                          (uint8_t *)s->maps, sizeof(s->maps), (uint8_t *)s->sets, sizeof(s->sets),
                          (uint8_t *)s->probs, sizeof(s->probs), (uint8_t *)s->filter, sizeof(s->filter),
                          (uint8_t *)s->history, sizeof(s->history), size, count, channels,
                          (int64_t)AVERROR_PATCHWELCOME, status))
        *status = (int64_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_dst_translate(uint64_t handle, uint64_t samples, uint64_t channel,
                           uint64_t channels)
{
    DSTJob *j = dst_job(handle);
    DSTContext *s = j->codec->priv_data;
    float *pcm = (float *)j->frame->data[0] + channel;
    ff_dsd2pcm_translate(&s->dsd[channel], samples, 0, (const uint8_t *)pcm,
                         channels * sizeof(*pcm), pcm, channels);
    return true;
}

bool ff_vive_dst_publish(uint64_t handle)
{
    *dst_job(handle)->got = 1;
    return true;
}

static av_cold int decode_init(AVCodecContext *codec)
{
    DSTJob j = { .codec = codec };
    uint64_t status;
    return vive_dst_open((uintptr_t)&j, codec->sample_rate, codec->ch_layout.nb_channels,
                         (int64_t)AVERROR_INVALIDDATA, (int64_t)AVERROR_PATCHWELCOME, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}

static int decode_frame(AVCodecContext *codec, AVFrame *frame, int *got, AVPacket *packet)
{
    DSTJob j = { codec, frame, packet, got };
    uint64_t status;
    return vive_dst_receive((uintptr_t)&j, (int64_t)packet->size, packet->data != NULL,
                            codec->sample_rate, codec->ch_layout.nb_channels,
                            (int64_t)AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_INVALIDDATA;
}
