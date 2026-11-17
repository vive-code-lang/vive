/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_rtp_h26x_encode.h"

typedef struct FFViveRTPH26x {
    AVFormatContext *format;
    RTPMuxContext *rtp;
    const uint8_t *input;
} FFViveRTPH26x;

static FFViveRTPH26x *h26x_sender(uint64_t job)
{
    return (FFViveRTPH26x *)(uintptr_t)job;
}

bool ff_vive_rh26_begin(uint64_t job, uint64_t *count)
{
    RTPMuxContext *s = h26x_sender(job)->rtp;
    s->timestamp = s->cur_timestamp;
    s->buf_ptr = s->buf;
    *count = s->buffered_nals;
    return true;
}

bool ff_vive_rh26_stage(uint64_t job, uint64_t size, uint64_t count)
{
    RTPMuxContext *s = h26x_sender(job)->rtp;
    s->buf_ptr = s->buf + size;
    s->buffered_nals = count;
    return true;
}

bool ff_vive_rh26_buffered(uint64_t job, uint64_t at, uint64_t size, uint64_t marker)
{
    FFViveRTPH26x *s = h26x_sender(job);
    ff_rtp_send_data(s->format, s->rtp->buf + at, size, marker);
    return true;
}

bool ff_vive_rh26_original(uint64_t job, uint64_t at, uint64_t size, uint64_t marker)
{
    FFViveRTPH26x *s = h26x_sender(job);
    ff_rtp_send_data(s->format, s->input + at, size, marker);
    return true;
}

bool ff_vive_rh26_describe(uint64_t job, uint64_t type, uint64_t size, uint64_t marker)
{
    av_log(h26x_sender(job)->format, AV_LOG_DEBUG, "Sending NAL %x of len %d M=%d\n",
           (unsigned)type, (int)size, (int)marker);
    return true;
}

bool ff_vive_rh26_oversized(uint64_t job, uint64_t size, uint64_t mode0)
{
    FFViveRTPH26x *s = h26x_sender(job);
    int limit = s->rtp->max_payload_size;
    if (mode0)
        av_log(s->format, AV_LOG_ERROR, "NAL size %d > %d, try -slice-max-size %d\n", (int)size, limit, limit);
    else
        av_log(s->format, AV_LOG_DEBUG, "NAL size %d > %d\n", (int)size, limit);
    return true;
}

void ff_rtp_send_h264_hevc(AVFormatContext *format, const uint8_t *data, int size)
{
    RTPMuxContext *s = format->priv_data;
    FFViveRTPH26x job = { format, s, data };
    int hevc = format->streams[0]->codecpar->codec_id == AV_CODEC_ID_HEVC;
    int mode0 = !hevc && (s->flags & FF_RTP_FLAG_H264_MODE0);
    vive_rtp_h26x_packet(data, size, s->buf, s->max_payload_size,
                         (uintptr_t)&job, hevc, mode0, s->nal_length_size);
}
