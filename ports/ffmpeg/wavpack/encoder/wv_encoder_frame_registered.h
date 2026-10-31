/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/internal.h"
#include "wv_encode_exports.h"

typedef struct WvFrameJob {
    WavPackEncodeContext *s;
    const AVFrame *frame;
    AVPacket *packet;
    int *got;
    WvPlaneSlot scratch[2];
} WvFrameJob;

bool ff_vive_wv_frame_slot(uint64_t job, uint64_t channel, uint64_t *key)
{
    WvFrameJob *j = (void *)(uintptr_t)job;
    *key = (uintptr_t)&j->scratch[channel];
    return true;
}

bool ff_vive_wv_packet_allocate(uint64_t job, uint64_t bytes, uint64_t *status,
                                uint64_t *present, uint64_t *extent)
{
    WvFrameJob *j = (void *)(uintptr_t)job;
    AVCodecContext *ctx = j->s->avctx;
    AVPacket *packet = j->packet;
    *status = ff_alloc_packet(ctx, packet, bytes);
    *present = packet->data != NULL || packet->buf != NULL;
    *extent = 0;
    if (packet->buf && packet->data) {
        uintptr_t offset = (uintptr_t)packet->data - (uintptr_t)packet->buf->data;
        if (offset <= packet->buf->size)
            *extent = packet->buf->size - offset;
    } else if (packet->data == ctx->internal->byte_buffer) {
        *extent = ctx->internal->byte_buffer_size;
    }
    if (packet->size < 0)
        *extent = 0;
    else
        *extent = FFMIN(*extent, packet->size);
    return true;
}

bool ff_vive_wv_frame_input(uint64_t job, uint64_t channel, uint64_t slot, uint64_t *status)
{
    WvFrameJob *j = (void *)(uintptr_t)job;
    *status = wv_input_plane(j->s, j->frame, channel, slot);
    return true;
}

bool ff_vive_wv_encode_block(uint64_t job, uint64_t flags,
                             uint64_t used, uint64_t left, uint64_t *bytes, uint64_t *status)
{
    WvFrameJob *j = (void *)(uintptr_t)job;
    WavPackEncodeContext *s = j->s;
    s->flags = flags;
    int result = wavpack_encode_block(s, s->samples[0], s->samples[1], j->packet->data + used, left);
    *bytes = result < 0 ? 0 : result;
    *status = result < 0 ? result : 0;
    return true;
}

bool ff_vive_wv_packet_publish(uint64_t job, uint64_t used, uint64_t index)
{
    WvFrameJob *j = (void *)(uintptr_t)job;
    j->s->sample_index = (int32_t)index;
    j->packet->size = used;
    *j->got = 1;
    return true;
}

bool ff_vive_wv_packet_discard(uint64_t job)
{
    WvFrameJob *j = (void *)(uintptr_t)job;
    av_packet_unref(j->packet);
    return true;
}

static int wavpack_encode_frame(AVCodecContext *ctx, AVPacket *packet, const AVFrame *frame, int *got)
{
    WavPackEncodeContext *s = ctx->priv_data;
    WvFrameJob job = {s, frame, packet, got, {{&s->samples[0], &s->samples_size[0]},
                                              {&s->samples[1], &s->samples_size[1]}}};
    uint64_t status;
    *got = 0;
    if (!frame)
        return AVERROR(EINVAL);
    s->block_samples = frame->nb_samples;
    return vive_wv_encoder_frame((uintptr_t)&job, ctx->ch_layout.nb_channels, frame->nb_samples,
                                 ctx->sample_fmt, (uint32_t)ctx->bits_per_raw_sample, ctx->sample_rate,
                                 (uint32_t)s->sample_index, AV_INPUT_BUFFER_PADDING_SIZE,
                                 AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR_EXTERNAL, &status)
           ? (int)(int64_t)status : AVERROR_EXTERNAL;
}
