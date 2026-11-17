/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtp_rx_rtcp.h>

typedef struct FFViveRxControl {
    RTPDemuxContext *rtp;
    URLContext *fd;
    AVIOContext *pb;
    uint8_t *data;
} FFViveRxControl;

static inline FFViveRxControl *rxcp(uint64_t job)
{
    return (FFViveRxControl *)(uintptr_t)job;
}

bool ff_vive_rxcp_now(uint64_t *time)
{
    *time = av_gettime_relative();
    return true;
}

bool ff_vive_rxcp_short_sr(uint64_t job, uint64_t *error)
{
    av_log(rxcp(job)->rtp->ic, AV_LOG_ERROR, "Invalid RTCP SR packet length\n");
    *error = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_rxcp_sender(uint64_t job, uint64_t ssrc, uint64_t ntp, uint64_t rtp,
                         uint64_t packets, uint64_t bytes, uint64_t reception)
{
    RTPDemuxContext *s = rxcp(job)->rtp;
    s->last_sr.ssrc = ssrc;
    s->last_sr.ntp_timestamp = ntp;
    s->last_sr.rtp_timestamp = rtp;
    s->last_sr.sender_nb_packets = packets;
    s->last_sr.sender_nb_bytes = bytes;
    s->pending_sr = 1;
    s->last_rtcp_reception_time = reception;
    return true;
}

bool ff_vive_rxcp_origin(uint64_t job, uint64_t *first, uint64_t *base)
{
    RTPDemuxContext *s = rxcp(job)->rtp;
    *first = s->first_rtcp_ntp_time;
    *base = s->base_timestamp;
    return true;
}

bool ff_vive_rxcp_set_origin(uint64_t job, uint64_t ntp, uint64_t base, uint64_t offset)
{
    RTPDemuxContext *s = rxcp(job)->rtp;
    s->first_rtcp_ntp_time = ntp;
    s->base_timestamp = base;
    s->rtcp_ts_offset = (int64_t)offset;
    return true;
}

bool ff_vive_rxcp_octets(uint64_t job, uint64_t *total, uint64_t *last)
{
    RTPDemuxContext *s = rxcp(job)->rtp;
    *total = s->octet_count;
    *last = s->last_octet_count;
    return true;
}

bool ff_vive_rxcp_count(uint64_t job, uint64_t total)
{
    rxcp(job)->rtp->octet_count = total;
    return true;
}

bool ff_vive_rxcp_mark_report(uint64_t job, uint64_t total)
{
    rxcp(job)->rtp->last_octet_count = total;
    return true;
}

bool ff_vive_rxcp_stats(uint64_t job, uint64_t *cycles, uint64_t *maximum, uint64_t *base,
                        uint64_t *received, uint64_t *prior, uint64_t *expected_prior, uint64_t *jitter)
{
    const RTPStatistics *p = &rxcp(job)->rtp->statistics;
    *cycles = p->cycles;
    *maximum = p->max_seq;
    *base = p->base_seq;
    *received = p->received;
    *prior = p->received_prior;
    *expected_prior = p->expected_prior;
    *jitter = p->jitter;
    return true;
}

bool ff_vive_rxcp_mark_stats(uint64_t job, uint64_t expected, uint64_t received)
{
    RTPStatistics *p = &rxcp(job)->rtp->statistics;
    p->received_prior = received;
    p->expected_prior = expected;
    return true;
}

bool ff_vive_rxcp_last_sender(uint64_t job, uint64_t *ntp, uint64_t *reception)
{
    RTPDemuxContext *s = rxcp(job)->rtp;
    *ntp = s->last_sr.ntp_timestamp;
    *reception = s->last_rtcp_reception_time;
    return true;
}

bool ff_vive_rxcp_ssrc(uint64_t job, uint64_t *id)
{
    *id = rxcp(job)->rtp->ssrc;
    return true;
}

bool ff_vive_rxcp_cname_length(uint64_t job, uint64_t *size)
{
    *size = strlen(rxcp(job)->rtp->hostname);
    return true;
}

bool ff_vive_rxcp_cname(uint64_t job, uint64_t size)
{
    FFViveRxControl *j = rxcp(job);
    avio_write(j->pb, (const uint8_t *)j->rtp->hostname, size);
    return true;
}

#define FF_VIVE_RXCP_PUT(bits, impl) \
    bool ff_vive_rxcp_w##bits(uint64_t job, uint64_t value) \
    { avio_w##impl(rxcp(job)->pb, value); return true; }
FF_VIVE_RXCP_PUT(8, 8)
FF_VIVE_RXCP_PUT(16, b16)
FF_VIVE_RXCP_PUT(32, b32)
#undef FF_VIVE_RXCP_PUT

bool ff_vive_rxcp_open(uint64_t job, uint64_t *ok)
{
    *ok = avio_open_dyn_buf(&rxcp(job)->pb) >= 0;
    return true;
}

bool ff_vive_rxcp_flush(uint64_t job)
{
    avio_flush(rxcp(job)->pb);
    return true;
}

bool ff_vive_rxcp_close(uint64_t job, uint64_t *size, uint64_t *has_buffer)
{
    FFViveRxControl *j = rxcp(job);
    *size = (uint32_t)avio_close_dyn_buf(j->pb, &j->data);
    *has_buffer = j->data != NULL;
    return true;
}

bool ff_vive_rxcp_send(uint64_t job, uint64_t size, uint64_t *status)
{
    FFViveRxControl *j = rxcp(job);
    *status = (uint32_t)ffurl_write(j->fd, j->data, size);
    return true;
}

bool ff_vive_rxcp_free(uint64_t job)
{
    av_free(rxcp(job)->data);
    return true;
}

bool ff_vive_rxcp_trace_size(uint64_t job, uint64_t size)
{
    av_log(rxcp(job)->rtp->ic, AV_LOG_TRACE, "sending %d bytes of RR\n", (int)size);
    return true;
}

bool ff_vive_rxcp_trace_sent(uint64_t job, uint64_t sent)
{
    av_log(rxcp(job)->rtp->ic, AV_LOG_TRACE, "result from ffurl_write: %d\n", (int32_t)sent);
    return true;
}

bool ff_vive_rxcp_queue(uint64_t job, uint64_t *previous, uint64_t *head)
{
    RTPDemuxContext *s = rxcp(job)->rtp;
    *previous = s->seq;
    *head = (uintptr_t)s->queue;
    return true;
}

bool ff_vive_rxcp_queued(uint64_t node, uint64_t *seq, uint64_t *next)
{
    const RTPPacket *p = (const RTPPacket *)(uintptr_t)node;
    *seq = p->seq;
    *next = (uintptr_t)p->next;
    return true;
}

bool ff_vive_rxcp_keyframe(uint64_t job, uint64_t *yes)
{
    RTPDemuxContext *s = rxcp(job)->rtp;
    *yes = s->handler && s->handler->need_keyframe && s->handler->need_keyframe(s->dynamic_protocol_context);
    return true;
}

bool ff_vive_rxcp_feedback_time(uint64_t job, uint64_t *time)
{
    *time = rxcp(job)->rtp->last_feedback_time;
    return true;
}

bool ff_vive_rxcp_set_feedback_time(uint64_t job, uint64_t time)
{
    rxcp(job)->rtp->last_feedback_time = time;
    return true;
}

bool ff_vive_rxcp_send_prefix(uint64_t job, uint64_t size)
{
    FFViveRxControl *j = rxcp(job);
    av_unused int sent = ffurl_write(j->fd, j->data, size);
    return true;
}

static int vive_rx_rtcp_parse(RTPDemuxContext *s, const uint8_t *buf, int len)
{
    FFViveRxControl j = { .rtp = s };
    uint64_t ret;
    return vive_rtp_rx_rtcp_parse(buf, FFMAX(len, 0), (uintptr_t)&j, &ret) ? (int32_t)ret : AVERROR_BUG;
}

static int vive_rx_send_rr(RTPDemuxContext *s, URLContext *fd, AVIOContext *avio, int count)
{
    FFViveRxControl j = { .rtp = s, .fd = fd, .pb = avio };
    uint64_t ret;
    return vive_rtp_rx_rtcp_report((uintptr_t)&j, fd || avio, fd != NULL, (uint32_t)count, &ret) ?
           (int32_t)ret : AVERROR_BUG;
}

static int vive_rx_feedback(RTPDemuxContext *s, URLContext *fd, AVIOContext *avio)
{
    FFViveRxControl j = { .rtp = s, .fd = fd, .pb = avio };
    uint64_t ret;
    return vive_rtp_rx_rtcp_feedback((uintptr_t)&j, fd || avio, fd != NULL, &ret) ? (int32_t)ret : AVERROR_BUG;
}

static void vive_rx_punch(URLContext *fd)
{
    uint8_t buffer[RTP_MIN_PACKET_LENGTH];
    FFViveRxControl j = { .fd = fd, .data = buffer };
    vive_rtp_rx_rtcp_punch(buffer, sizeof(buffer), (uintptr_t)&j);
}
