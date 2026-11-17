/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFViveRtpInput {
    RTPDemuxContext *s;
    AVPacket *pkt;
    uint8_t **owner, *data;
    int size;
} FFViveRtpInput;

static inline FFViveRtpInput *rq_input(uint64_t job) { return (void *)(uintptr_t)job; }
static inline RTPDemuxContext *rq_context(uint64_t ctx) { return (void *)(uintptr_t)ctx; }

bool ff_vive_rq_snapshot(uint64_t ctx, uint64_t *seq, uint64_t *head, uint64_t *count, uint64_t *capacity)
{
    RTPDemuxContext *s = rq_context(ctx);
    *seq = s->seq;
    *head = (uintptr_t)s->queue;
    *count = (uint32_t)s->queue_len;
    *capacity = (uint32_t)s->queue_size;
    return true;
}

bool ff_vive_rq_node(uint64_t node, uint64_t *seq, uint64_t *next, uint64_t *received)
{
    RTPPacket *p = (void *)(uintptr_t)node;
    *seq = p->seq;
    *next = (uintptr_t)p->next;
    *received = p->recvtime;
    return true;
}

bool ff_vive_rq_retire(uint64_t ctx)
{
    RTPDemuxContext *s = rq_context(ctx);
    RTPPacket *p = s->queue;
    s->queue = p->next;
    av_freep(&p->buf);
    av_free(p);
    s->queue_len--;
    return true;
}

bool ff_vive_rq_reset_state(uint64_t ctx)
{
    RTPDemuxContext *s = rq_context(ctx);
    s->seq = s->prev_ret = s->queue_len = 0;
    return true;
}

bool ff_vive_rq_process(uint64_t job, uint64_t node, uint64_t *status)
{
    FFViveRtpInput *j = rq_input(job);
    RTPPacket *p = (void *)(uintptr_t)node;
    *status = (uint32_t)vive_rx_parse_internal(j->s, j->pkt, p ? p->buf : j->data, p ? p->len : j->size);
    return true;
}

bool ff_vive_rq_insert(uint64_t job, uint64_t previous, uint64_t seq, uint64_t *status)
{
    FFViveRtpInput *j = rq_input(job);
    RTPPacket *p = av_mallocz(sizeof(*p));
    if (!p) {
        *status = (uint32_t)AVERROR(ENOMEM);
        return true;
    }
    RTPPacket **link = previous ? &((RTPPacket *)(uintptr_t)previous)->next : &j->s->queue;
    *p = (RTPPacket){ .seq = seq, .len = j->size, .buf = j->data, .recvtime = av_gettime_relative(), .next = *link };
    *link = p;
    j->s->queue_len++;
    *status = 0;
    return true;
}

bool ff_vive_rq_commit(uint64_t job)
{
    *rq_input(job)->owner = NULL;
    return true;
}

bool ff_vive_rq_previous(uint64_t ctx, uint64_t *status)
{
    *status = (uint32_t)rq_context(ctx)->prev_ret;
    return true;
}

bool ff_vive_rq_set_previous(uint64_t ctx, uint64_t status)
{
    rq_context(ctx)->prev_ret = (int32_t)status;
    return true;
}

bool ff_vive_rq_drain(uint64_t job, uint64_t *available, uint64_t *status)
{
    FFViveRtpInput *j = rq_input(job);
    RTPDemuxContext *s = j->s;
    *available = s->handler && s->handler->parse_packet;
    *status = 0;
    if (*available) {
        uint32_t timestamp = RTP_NOTS_VALUE;
        *status = (uint32_t)s->handler->parse_packet(s->ic, s->dynamic_protocol_context, s->st, j->pkt,
                                                    &timestamp, NULL, 0, 0, 0);
        vive_rx_finalize(s, j->pkt, timestamp);
    }
    return true;
}

bool ff_vive_rq_mode(uint64_t ctx, uint64_t *stream, uint64_t *encrypted)
{
    RTPDemuxContext *s = rq_context(ctx);
    *stream = s->st != NULL;
    *encrypted = s->srtp_enabled;
    return true;
}

bool ff_vive_rq_decrypt(uint64_t job, uint64_t *status)
{
    FFViveRtpInput *j = rq_input(job);
    *status = (uint32_t)ff_srtp_decrypt(&j->s->srtp, j->data, &j->size);
    return true;
}

bool ff_vive_rq_input(uint64_t job, uint64_t ctx, uint64_t *status)
{
    FFViveRtpInput *j = rq_input(job);
    return vive_rtp_demux_take(j->data, FFMAX(0, j->size), job, ctx, j->data != NULL, status);
}

bool ff_vive_rq_control(uint64_t job, uint64_t *status)
{
    FFViveRtpInput *j = rq_input(job);
    *status = (uint32_t)vive_rx_rtcp_parse(j->s, j->data, j->size);
    return true;
}

bool ff_vive_rq_jitter(uint64_t job, uint64_t stamp)
{
    FFViveRtpInput *j = rq_input(job);
    uint32_t arrival = av_rescale_q(av_gettime_relative(), AV_TIME_BASE_Q, j->s->st->time_base);
    vive_rx_jitter(&j->s->statistics, stamp, arrival);
    return true;
}

bool ff_vive_rq_full(uint64_t ctx)
{
    av_log(rq_context(ctx)->ic, AV_LOG_WARNING, "jitter buffer full\n");
    return true;
}
bool ff_vive_rq_missing(uint64_t ctx, uint64_t n)
{
    av_log(rq_context(ctx)->ic, AV_LOG_WARNING, "RTP: missed %d packets\n", (int32_t)n);
    return true;
}
bool ff_vive_rq_old(uint64_t ctx)
{
    av_log(rq_context(ctx)->ic, AV_LOG_WARNING, "RTP: dropping old packet received too late\n");
    return true;
}

int ff_rtp_parse_packet(RTPDemuxContext *s, AVPacket *pkt, uint8_t **buf, int size)
{
    FFViveRtpInput j = {s, pkt, buf, buf ? *buf : NULL, size};
    uint64_t status;
    return vive_rtp_demux_receive((uintptr_t)&j, (uintptr_t)s, buf != NULL, &status) ? (int32_t)status : AVERROR_BUG;
}

void ff_rtp_reset_packet_queue(RTPDemuxContext *s)
{
    vive_rtp_demux_reset((uintptr_t)s);
}

int64_t ff_rtp_queued_packet_time(RTPDemuxContext *s)
{
    uint64_t time;
    return vive_rtp_demux_queue_time((uintptr_t)s, &time) ? (int64_t)time : 0;
}
