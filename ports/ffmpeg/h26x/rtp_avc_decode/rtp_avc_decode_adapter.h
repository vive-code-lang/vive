/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtp_avc_decode.h>
#include <rtp_avc_sdp.h>

typedef struct FFViveAvcRtpPacket {
    AVFormatContext *format;
    AVPacket *packet;
    const uint8_t *data, *header;
    int size, header_size;
    int *counters, stream;
} FFViveAvcRtpPacket;

static inline FFViveAvcRtpPacket *ravc(uint64_t job)
{
    return (FFViveAvcRtpPacket *)(uintptr_t)job;
}

bool ff_vive_ravc_alloc(uint64_t job, uint64_t size, uint64_t *status)
{
    *status = (uint32_t)av_new_packet(ravc(job)->packet, (int32_t)size);
    return true;
}

bool ff_vive_ravc_count(uint64_t job, uint64_t kind)
{
    int *counters = ravc(job)->counters;
    if (counters)
        counters[kind]++;
    return true;
}

bool ff_vive_ravc_fill_aggregate(uint64_t job, uint64_t skip, uint64_t mask, uint64_t *status)
{
    FFViveAvcRtpPacket *j = ravc(job);
    *status = 0;
    return vive_rtp_avc_copy_aggregate(j->data, j->size, j->packet->data, j->packet->size,
                                        job, skip, mask);
}

bool ff_vive_ravc_fill_fragment(uint64_t job, uint64_t start, uint64_t *status)
{
    FFViveAvcRtpPacket *j = ravc(job);
    *status = 0;
    return vive_rtp_avc_copy_fragment(j->data, j->size, j->header, j->header_size,
                                       j->packet->data, j->packet->size, start);
}

bool ff_vive_ravc_oversize(uint64_t job, uint64_t declared, uint64_t remaining, uint64_t *status)
{
    av_log(ravc(job)->format, AV_LOG_ERROR, "nal size exceeds length: %d %d\n",
           (int)declared, (int)remaining);
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

int ff_h264_handle_aggregated_packet(AVFormatContext *ctx, PayloadContext *data, AVPacket *pkt,
                                      const uint8_t *buf, int len, int skip_between, int *counters,
                                      int mask)
{
    FFViveAvcRtpPacket j = { .format = ctx, .packet = pkt, .data = buf,
                             .size = FFMAX(0, len), .counters = counters };
    uint64_t status;
    return vive_rtp_avc_aggregate(buf, j.size, (uintptr_t)&j, skip_between, mask, &status) ?
           (int32_t)status : AVERROR_INVALIDDATA;
}

int ff_h264_handle_frag_packet(AVPacket *pkt, const uint8_t *buf, int len, int start_bit,
                               const uint8_t *nal_header, int nal_header_len)
{
    FFViveAvcRtpPacket j = { .packet = pkt, .data = buf, .size = len,
                             .header = nal_header, .header_size = nal_header_len };
    uint64_t status;
    return vive_rtp_avc_fragment((uintptr_t)&j, (uint32_t)len, !!start_bit,
                                  (uint32_t)nal_header_len, &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}

bool ff_vive_ravc_single(uint64_t job, uint64_t *status)
{
    FFViveAvcRtpPacket *j = ravc(job);
    *status = (uint32_t)ff_h264_handle_frag_packet(j->packet, j->data, j->size, 1, NULL, 0);
    return true;
}

bool ff_vive_ravc_stap(uint64_t job, uint64_t *status)
{
    FFViveAvcRtpPacket *j = ravc(job);
    *status = (uint32_t)ff_h264_handle_aggregated_packet(j->format, NULL, j->packet, j->data + 1,
                                                         j->size - 1, 0, j->counters, NAL_MASK);
    return true;
}

bool ff_vive_ravc_fu(uint64_t job, uint64_t start, uint64_t header, uint64_t *status)
{
    FFViveAvcRtpPacket *j = ravc(job);
    uint8_t byte = header;
    *status = (uint32_t)ff_h264_handle_frag_packet(j->packet, j->data + 2, j->size - 2, start, &byte, 1);
    return true;
}

bool ff_vive_ravc_stream(uint64_t job)
{
    FFViveAvcRtpPacket *j = ravc(job);
    j->packet->stream_index = j->stream;
    return true;
}

bool ff_vive_ravc_empty(uint64_t job, uint64_t *status)
{
    av_log(ravc(job)->format, AV_LOG_ERROR, "Empty H.264 RTP packet\n");
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_ravc_short(uint64_t job, uint64_t *status)
{
    av_log(ravc(job)->format, AV_LOG_ERROR, "Too short data for FU-A H.264 RTP packet\n");
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_ravc_missing(uint64_t job, uint64_t kind, uint64_t *status)
{
    avpriv_report_missing_feature(ravc(job)->format, "RTP H.264 NAL unit type %d", (int)kind);
    *status = (uint32_t)AVERROR_PATCHWELCOME;
    return true;
}

bool ff_vive_ravc_undefined(uint64_t job, uint64_t kind, uint64_t *status)
{
    av_log(ravc(job)->format, AV_LOG_ERROR, "Undefined type (%d)\n", (int)kind);
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

static int h264_handle_packet(AVFormatContext *ctx, PayloadContext *data, AVStream *st, AVPacket *pkt,
                              uint32_t *timestamp, const uint8_t *buf, int len, uint16_t seq, int flags)
{
    FFViveAvcRtpPacket j = { .format = ctx, .packet = pkt, .data = buf, .size = len,
                             .counters = NAL_COUNTERS, .stream = st->index };
    uint64_t status;
    return vive_rtp_avc_receive(buf, len, (uintptr_t)&j, &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}
