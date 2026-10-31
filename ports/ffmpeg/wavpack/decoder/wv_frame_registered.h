/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_decode_exports.h"

typedef struct WvFrameJob {
    AVCodecContext *av;
    WavpackContext *wc;
    AVFrame *frame;
    const AVPacket *packet;
    int *got;
    int new_progress;
} WvFrameJob;

static WvFrameJob *wv_frame_job(uint64_t h)
{
    return (void *)(uintptr_t)h;
}

bool ff_vive_wv_begin(uint64_t h, uint64_t samples)
{
    WavpackContext *wc = wv_frame_job(h)->wc;
    wc->ch_offset = 0;
    wc->samples = samples;
    return true;
}

bool ff_vive_wv_modulation(uint64_t h, uint64_t dsd)
{
    wv_frame_job(h)->wc->modulation = dsd ? MODULATION_DSD : MODULATION_PCM;
    return true;
}

bool ff_vive_wv_block(uint64_t h, uint64_t block, uint64_t at, uint64_t size, uint64_t *rc)
{
    WvFrameJob *j = wv_frame_job(h);
    *rc = wavpack_decode_block(j->av, j->frame, block, j->packet->data + at, size, &j->new_progress);
    return true;
}

bool ff_vive_wv_state(uint64_t h, uint64_t *coded, uint64_t *channels, uint64_t *flags)
{
    WvFrameJob *j = wv_frame_job(h);
    *coded = j->wc->ch_offset;
    *channels = j->av->ch_layout.nb_channels;
    *flags = !!j->wc->prev_progress | (!!j->wc->curr_progress << 1) |
             (!!j->wc->dsdctx << 2) | (!!j->new_progress << 3);
    return true;
}

bool ff_vive_wv_await(uint64_t h)
{
    ff_thread_progress_await(wv_frame_job(h)->wc->prev_progress, INT_MAX);
    return true;
}

bool ff_vive_wv_translate(uint64_t h, uint64_t channels, uint64_t lsb, uint64_t input_stride, uint64_t output_stride)
{
    WvFrameJob *j = wv_frame_job(h);
    WvDsdChannels job = { j->frame, lsb, input_stride, output_stride };
    j->av->execute2(j->av, dsd_channel, &job, NULL, channels);
    return true;
}

bool ff_vive_wv_signal(uint64_t h)
{
    ff_thread_progress_report(wv_frame_job(h)->wc->curr_progress, INT_MAX);
    return true;
}

bool ff_vive_wv_diagnostic(uint64_t h, uint64_t event, uint64_t block, uint64_t value, uint64_t left)
{
    AVCodecContext *av = wv_frame_job(h)->av;
    switch (event) {
    case 0: av_log(av, AV_LOG_ERROR, "Invalid number of samples: %d\n", (int)value); break;
    case 1: av_log(av, AV_LOG_ERROR, "Block %d has invalid size (size %d vs. %d bytes left)\n",
                   (int)block, (int)value, (int)left); break;
    case 2: av_log(av, AV_LOG_ERROR, "Not enough channels coded in a packet.\n"); break;
    }
    return true;
}

bool ff_vive_wv_unref(uint64_t h)
{
    av_frame_unref(wv_frame_job(h)->frame);
    return true;
}

bool ff_vive_wv_got(uint64_t h)
{
    *wv_frame_job(h)->got = 1;
    return true;
}

static int wavpack_decode_frame(AVCodecContext *av, AVFrame *frame, int *got, AVPacket *packet)
{
    WvFrameJob job = { av, av->priv_data, frame, packet, got };
    uint64_t size, extent;
    uintptr_t offset = packet->buf ? (uintptr_t)packet->data - (uintptr_t)packet->buf->data : 0;
    if (!vive_wv_packet_view((uint64_t)packet->size, !!packet->data, !!packet->buf, offset,
                             packet->buf ? packet->buf->size : 0, AV_INPUT_BUFFER_PADDING_SIZE, &size, &extent))
        return AVERROR_EXTERNAL;
    job.wc->packet_end = extent ? packet->data + extent : packet->data;
    uint64_t result;
    bool ok = vive_wv_receive((uintptr_t)&job, packet->data, size, packet->size,
                              AVERROR_INVALIDDATA, AVERROR_EXTERNAL, &result);
    job.wc->packet_end = NULL;
    return ok ? (int)result : AVERROR_EXTERNAL;
}
