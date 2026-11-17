/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtp_rx_payload.h>

typedef struct FFViveRxPayload {
    RTPDemuxContext *s;
    AVPacket *pkt;
    const uint8_t *input;
    AVRTCPSenderReport *report;
    AVProducerReferenceTime *reference;
} FFViveRxPayload;

static inline FFViveRxPayload *rxpl(uint64_t job)
{
    return (FFViveRxPayload *)(uintptr_t)job;
}

static inline RTPStatistics *rxpl_stats(uint64_t p)
{
    return (RTPStatistics *)(uintptr_t)p;
}

bool ff_vive_rxpl_zero_stats(uint64_t p)
{
    memset(rxpl_stats(p), 0, sizeof(RTPStatistics));
    return true;
}

bool ff_vive_rxpl_sequence(uint64_t p, uint64_t *highest, uint64_t *cycles,
                           uint64_t *bad, uint64_t *probation, uint64_t *received)
{
    RTPStatistics *s = rxpl_stats(p);
    *highest = s->max_seq;
    *cycles = s->cycles;
    *bad = s->bad_seq;
    *probation = (uint32_t)s->probation;
    *received = s->received;
    return true;
}

bool ff_vive_rxpl_set_sequence(uint64_t p, uint64_t highest, uint64_t cycles,
                               uint64_t bad, uint64_t probation, uint64_t received)
{
    RTPStatistics *s = rxpl_stats(p);
    s->max_seq = highest;
    s->cycles = cycles;
    s->bad_seq = bad;
    s->probation = (int32_t)probation;
    s->received = received;
    return true;
}

bool ff_vive_rxpl_window(uint64_t p, uint64_t base, uint64_t expected_prior,
                         uint64_t received_prior, uint64_t jitter, uint64_t transit)
{
    RTPStatistics *s = rxpl_stats(p);
    s->base_seq = base;
    s->expected_prior = expected_prior;
    s->received_prior = received_prior;
    s->jitter = jitter;
    s->transit = transit;
    return true;
}

bool ff_vive_rxpl_history(uint64_t p, uint64_t *transit, uint64_t *jitter)
{
    RTPStatistics *s = rxpl_stats(p);
    *transit = s->transit;
    *jitter = s->jitter;
    return true;
}

bool ff_vive_rxpl_set_jitter(uint64_t p, uint64_t transit, uint64_t jitter)
{
    RTPStatistics *s = rxpl_stats(p);
    s->transit = transit;
    s->jitter = jitter;
    return true;
}

bool ff_vive_rxpl_source(uint64_t job, uint64_t ssrc, uint64_t *kind, uint64_t *previous, uint64_t *stats)
{
    RTPDemuxContext *s = rxpl(job)->s;
    s->ssrc = ssrc;
    *kind = (uint32_t)s->payload_type;
    *previous = s->seq;
    *stats = (uintptr_t)&s->statistics;
    return true;
}

bool ff_vive_rxpl_bad_seq(uint64_t job, uint64_t kind, uint64_t seq, uint64_t expected)
{
    av_log(rxpl(job)->s->ic, AV_LOG_ERROR, "RTP: PT=%02x: bad cseq %04x expected=%04x\n",
           (int)kind, (int)seq, (int)expected);
    return true;
}

bool ff_vive_rxpl_record_seq(uint64_t job, uint64_t seq)
{
    rxpl(job)->s->seq = seq;
    return true;
}

bool ff_vive_rxpl_consumer(uint64_t job, uint64_t *callback, uint64_t *stream)
{
    RTPDemuxContext *s = rxpl(job)->s;
    *callback = s->handler && s->handler->parse_packet;
    *stream = s->st != NULL;
    return true;
}

bool ff_vive_rxpl_dispatch(uint64_t job, uint64_t pos, uint64_t size, uint64_t stamp,
                           uint64_t seq, uint64_t flags, uint64_t *status, uint64_t *clock)
{
    FFViveRxPayload *p = rxpl(job);
    RTPDemuxContext *s = p->s;
    uint32_t ts = stamp;
    *status = (uint32_t)s->handler->parse_packet(s->ic, s->dynamic_protocol_context, s->st, p->pkt,
                                                 &ts, p->input + pos, size, seq, flags);
    *clock = ts;
    return true;
}

bool ff_vive_rxpl_alloc(uint64_t job, uint64_t size, uint64_t *status)
{
    *status = (uint32_t)av_new_packet(rxpl(job)->pkt, size);
    return true;
}

bool ff_vive_rxpl_fill(uint64_t job, uint64_t at, uint64_t size)
{
    FFViveRxPayload *p = rxpl(job);
    bool ok = vive_rtp_rx_raw(p->input + at, size, p->pkt->data, p->pkt->size);
    p->pkt->stream_index = p->s->st->index;
    return ok;
}

bool ff_vive_rxpl_invalid_address(uint64_t *status)
{
    *status = (uint32_t)AVERROR(EINVAL);
    return true;
}

bool ff_vive_rxpl_invalid_payload(uint64_t *status)
{
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_rxpl_packet_times(uint64_t job, uint64_t *pending, uint64_t *pts, uint64_t *dts)
{
    FFViveRxPayload *p = rxpl(job);
    *pending = p->s->pending_sr;
    *pts = p->pkt->pts;
    *dts = p->pkt->dts;
    return true;
}

bool ff_vive_rxpl_alloc_report(uint64_t job, uint64_t *ok)
{
    FFViveRxPayload *p = rxpl(job);
    p->report = (AVRTCPSenderReport *)av_packet_new_side_data(p->pkt, AV_PKT_DATA_RTCP_SR, sizeof(*p->report));
    *ok = p->report != NULL;
    return true;
}

bool ff_vive_rxpl_copy_report(uint64_t job)
{
    FFViveRxPayload *p = rxpl(job);
    memcpy(p->report, &p->s->last_sr, sizeof(*p->report));
    return true;
}

bool ff_vive_rxpl_clear_pending(uint64_t job)
{
    rxpl(job)->s->pending_sr = 0;
    return true;
}

bool ff_vive_rxpl_missing_report(uint64_t job)
{
    av_log(rxpl(job)->s->ic, AV_LOG_WARNING, "rtpdec: failed to add SR sidedata\n");
    return true;
}

bool ff_vive_rxpl_last_report(uint64_t job, uint64_t *ntp, uint64_t *rtp)
{
    const AVRTCPSenderReport *sr = &rxpl(job)->s->last_sr;
    *ntp = sr->ntp_timestamp;
    *rtp = sr->rtp_timestamp;
    return true;
}

bool ff_vive_rxpl_timebase(uint64_t job, uint64_t *num, uint64_t *den)
{
    AVRational tb = rxpl(job)->s->st->time_base;
    *num = (int64_t)tb.num;
    *den = (int64_t)tb.den;
    return true;
}

bool ff_vive_rxpl_alloc_reference(uint64_t job, uint64_t *ok)
{
    FFViveRxPayload *p = rxpl(job);
    p->reference = (AVProducerReferenceTime *)av_packet_new_side_data(p->pkt, AV_PKT_DATA_PRFT, sizeof(*p->reference));
    *ok = p->reference != NULL;
    return true;
}

bool ff_vive_rxpl_put_reference(uint64_t job, uint64_t wallclock, uint64_t flags)
{
    AVProducerReferenceTime *p = rxpl(job)->reference;
    p->wallclock = (int64_t)wallclock;
    p->flags = flags;
    return true;
}

bool ff_vive_rxpl_missing_reference(uint64_t job)
{
    av_log(rxpl(job)->s->ic, AV_LOG_WARNING, "rtpdec: failed to set prft");
    return true;
}

bool ff_vive_rxpl_streams(uint64_t job, uint64_t *count)
{
    *count = rxpl(job)->s->ic->nb_streams;
    return true;
}

bool ff_vive_rxpl_timing(uint64_t job, uint64_t *range, uint64_t *offset, uint64_t *first,
                         uint64_t *base, uint64_t *stamp, uint64_t *unwrapped)
{
    RTPDemuxContext *s = rxpl(job)->s;
    *range = s->range_start_offset;
    *offset = s->rtcp_ts_offset;
    *first = s->first_rtcp_ntp_time;
    *base = s->base_timestamp;
    *stamp = s->timestamp;
    *unwrapped = s->unwrapped_timestamp;
    return true;
}

bool ff_vive_rxpl_put_timing(uint64_t job, uint64_t base, uint64_t stamp, uint64_t unwrapped)
{
    RTPDemuxContext *s = rxpl(job)->s;
    s->base_timestamp = base;
    s->timestamp = stamp;
    s->unwrapped_timestamp = (int64_t)unwrapped;
    return true;
}

bool ff_vive_rxpl_put_pts(uint64_t job, uint64_t pts)
{
    rxpl(job)->pkt->pts = (int64_t)pts;
    return true;
}

static void vive_rx_init_statistics(RTPStatistics *s, uint16_t base)
{
    vive_rtp_rx_init_statistics((uintptr_t)s, base);
}

static void vive_rx_jitter(RTPStatistics *s, uint32_t sent, uint32_t arrival)
{
    vive_rtp_rx_jitter((uintptr_t)s, sent, arrival);
}

static void vive_rx_finalize(RTPDemuxContext *s, AVPacket *pkt, uint32_t stamp)
{
    FFViveRxPayload j = { .s = s, .pkt = pkt };
    vive_rtp_rx_finalize((uintptr_t)&j, stamp);
}

static int vive_rx_parse_internal(RTPDemuxContext *s, AVPacket *pkt, const uint8_t *data, int size)
{
    FFViveRxPayload j = { .s = s, .pkt = pkt, .input = data };
    uint64_t ret;
    return vive_rtp_rx_parse_internal(data, size, (uintptr_t)&j, &ret) ? (int32_t)ret : AVERROR_BUG;
}
