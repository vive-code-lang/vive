/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included by libavformat/rtpdec_mpa_robust.c after PayloadContext. */
#include "vive_mpa_rtp.h"

typedef struct MpaRobustCall {
    AVFormatContext *ctx;
    PayloadContext *data;
    AVStream *stream;
    AVPacket *packet;
    uint32_t *timestamp;
} MpaRobustCall;

static MpaRobustCall *mpa_robust_call(uint64_t job)
{
    return (MpaRobustCall *)(uintptr_t)job;
}

bool ff_vive_mpar_log(uint64_t job, uint64_t reason, uint64_t detail)
{
    AVFormatContext *ctx = mpa_robust_call(job)->ctx;
    switch (reason) {
    case 0: av_log(ctx, AV_LOG_ERROR, "Invalid %d bytes packet\n", (int32_t)detail); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "Invalid frame\n"); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "Out of memory.\n"); break;
    case 3: av_log(ctx, AV_LOG_WARNING, "Received packet without a start fragment; dropping.\n"); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "Invalid packet received\n"); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "Error occurred when getting fragment buffer.\n"); break;
    }
    return true;
}

bool ff_vive_mpar_packet_new(uint64_t job, uint64_t size, uint64_t *ret)
{
    *ret = (uint32_t)av_new_packet(mpa_robust_call(job)->packet, size);
    return true;
}

bool ff_vive_mpar_packet_fill(uint64_t job, const uint8_t *src, size_t size)
{
    MpaRobustCall *j = mpa_robust_call(job);
    j->packet->stream_index = j->stream->index;
    memcpy(j->packet->data, src, size);
    return true;
}

bool ff_vive_mpar_packet_unref(uint64_t job)
{
    av_packet_unref(mpa_robust_call(job)->packet);
    return true;
}

bool ff_vive_mpar_split_alloc(uint64_t job, uint64_t size, uint64_t *ok)
{
    PayloadContext *data = mpa_robust_call(job)->data;
    data->split_buf_size = size;
    data->split_buf = av_malloc(size);
    data->split_pos = 0;
    *ok = !!data->split_buf;
    return true;
}

bool ff_vive_mpar_split_fill(uint64_t job, const uint8_t *src, size_t size)
{
    memcpy(mpa_robust_call(job)->data->split_buf, src, size);
    return true;
}

bool ff_vive_mpar_split_pos(uint64_t job, uint64_t pos)
{
    mpa_robust_call(job)->data->split_pos = pos;
    return true;
}

bool ff_vive_mpar_split_drop(uint64_t job)
{
    av_freep(&mpa_robust_call(job)->data->split_buf);
    return true;
}

bool ff_vive_mpar_split_close(uint64_t job)
{
    av_free(mpa_robust_call(job)->data->split_buf);
    return true;
}

bool ff_vive_mpar_fragment_drop(uint64_t job)
{
    ffio_free_dyn_buf(&mpa_robust_call(job)->data->fragment);
    return true;
}

bool ff_vive_mpar_clock(uint64_t job, uint64_t *timestamp)
{
    *timestamp = *mpa_robust_call(job)->timestamp;
    return true;
}

bool ff_vive_mpar_fragment_start(uint64_t job, uint64_t size, uint64_t current,
                                 uint64_t *ret)
{
    PayloadContext *data = mpa_robust_call(job)->data;
    data->adu_size = size;
    data->cur_size = current;
    data->timestamp = *mpa_robust_call(job)->timestamp;
    *ret = (uint32_t)avio_open_dyn_buf(&data->fragment);
    return true;
}

bool ff_vive_mpar_fragment_write(uint64_t job, const uint8_t *src, size_t size)
{
    avio_write(mpa_robust_call(job)->data->fragment, src, size);
    return true;
}

bool ff_vive_mpar_fragment_size(uint64_t job, uint64_t current)
{
    mpa_robust_call(job)->data->cur_size = current;
    return true;
}

bool ff_vive_mpar_finalize(uint64_t job, uint64_t *ret)
{
    MpaRobustCall *j = mpa_robust_call(job);
    *ret = (uint32_t)ff_rtp_finalize_packet(j->packet, &j->data->fragment, j->stream->index);
    return true;
}

static void mpa_robust_close_context(PayloadContext *data)
{
    MpaRobustCall job = { .data = data };
    vive_mpa_rtp_close((uintptr_t)&job);
}

static int mpa_robust_parse_packet(AVFormatContext *ctx, PayloadContext *data,
                                   AVStream *st, AVPacket *pkt, uint32_t *timestamp,
                                   const uint8_t *buf, int len, uint16_t seq, int flags)
{
    MpaRobustCall job = { ctx, data, st, pkt, timestamp };
    const int replay = buf == NULL;
    const uint8_t *src = replay ? data->split_buf : buf;
    const int length = replay ? data->split_buf_size : len;
    uint64_t status;
    if (!vive_mpa_rtp_parse(src, src && length > 0 ? length : 0, (uintptr_t)&job,
                            replay, replay ? data->split_pos : 0, (uint32_t)length,
                            !!data->fragment, data->adu_size, data->cur_size,
                            data->timestamp, (uint32_t)AVERROR(EAGAIN),
                            (uint32_t)AVERROR_INVALIDDATA, (uint32_t)AVERROR(ENOMEM), &status))
        return AVERROR_EXTERNAL;
    return (int32_t)status;
}
