/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavutil/bprint.h"
#include "libavformat/rtpdec.c"
#include <rtp_rx_payload_adapter.h>

typedef struct Capture {
    AVBPrint logs, callback;
    unsigned calls;
} Capture;

static Capture *capture;

static void log_event(void *ctx, int level, const char *fmt, va_list ap)
{
    if (capture)
        av_vbprintf(&capture->logs, fmt, ap);
}

static int handler_packet(AVFormatContext *ctx, PayloadContext *priv, AVStream *st,
                          AVPacket *pkt, uint32_t *stamp, const uint8_t *buf, int size,
                          uint16_t seq, int flags)
{
    const unsigned mode = (uintptr_t)priv;
    av_bprintf(&capture->callback, "%u/%d/%d/%d/%u/", *stamp, seq, flags, size,
               st != NULL);
    av_bprint_append_data(&capture->callback, (const char *)buf, size);
    capture->calls++;
    if (mode & 1)
        *stamp = mode & 2 ? RTP_NOTS_VALUE : *stamp - 0x80001001U;
    if (mode & 4)
        pkt->pts = seq;
    if (mode & 8)
        pkt->dts = 37;
    pkt->stream_index = 21;
    static const int returns[] = { 0, 1, -1, AVERROR_INVALIDDATA };
    return returns[mode & 3];
}

static const RTPDynamicProtocolHandler handler = { .parse_packet = handler_packet };
static const RTPDynamicProtocolHandler no_packet;

static unsigned stream_count[2], side_counts[2], refuse_count;

static int equal_packet(const AVPacket *a, const AVPacket *b)
{
    if (a->pts != b->pts || a->dts != b->dts || a->duration != b->duration ||
        a->flags != b->flags || a->pos != b->pos || a->stream_index != b->stream_index ||
        a->size != b->size || a->side_data_elems != b->side_data_elems ||
        !!a->buf != !!b->buf || (a->size && memcmp(a->data,b->data,a->size)))
        return 0;
    for (int i = 0; i < a->side_data_elems; i++) {
        const AVPacketSideData *l = &a->side_data[i], *r = &b->side_data[i];
        if (l->type != r->type || l->size != r->size || memcmp(l->data,r->data,l->size))
            return 0;
        if (l->type == AV_PKT_DATA_RTCP_SR)
            side_counts[0]++;
        if (l->type == AV_PKT_DATA_PRFT)
            side_counts[1]++;
    }
    return 1;
}

static void init_context(RTPDemuxContext *s, AVFormatContext *f, unsigned k)
{
    memset(s,0,sizeof(*s));
    s->ic = f;
    s->st = k % 19 ? f->streams[0] : NULL;
    s->handler = k % 5 < 3 ? &handler : k % 5 == 3 ? &no_packet : NULL;
    s->dynamic_protocol_context = (PayloadContext *)(uintptr_t)(k % 16);
    s->ssrc = k * 3629;
    s->payload_type = 96;
    s->seq = 11 * k;
    s->statistics.max_seq = k % 7 ? 37 * k : 65535;
    s->statistics.cycles = k % 4 << 16;
    s->statistics.base_seq = k;
    s->statistics.probation = k % 8 < 5 ? 0 : k % 2 + 1;
    s->statistics.received = k % 37 ? k : UINT32_MAX;
    s->statistics.transit = k % 4 ? k * 123456U : 0;
    s->statistics.expected_prior = k * 197;
    s->statistics.received_prior = k * 193;
    s->statistics.jitter = k % 9 ? UINT32_MAX - k * 87U : 0;
    s->pending_sr = k % 3 == 1;
    s->last_sr.ntp_timestamp = s->st && k % 3 ? UINT64_C(0xdf5bf01200000000) + k * UINT64_C(0x10001001) : AV_NOPTS_VALUE;
    s->last_sr.rtp_timestamp = k & 2 ? 0xfffffff1 : 0x70000000U;
    s->last_sr.ssrc = k * 123;
    s->last_sr.sender_nb_packets = k * k;
    s->last_sr.sender_nb_bytes = UINT32_MAX - 257 * k;
    s->first_rtcp_ntp_time = s->last_sr.ntp_timestamp + (k & 1 ? -UINT64_C(0xc1345678) : UINT64_C(0xc1345678));
    s->range_start_offset = 412 - (int)k;
    s->rtcp_ts_offset = (int32_t)(0x80000003U + k * 123);
    s->timestamp = k % 3 ? k * 12387 : 0;
    s->base_timestamp = k % 7 ? 0x80000012U + k : 0;
    s->unwrapped_timestamp = (k & 1 ? INT64_C(0x17fffffffe) : -INT64_C(0x100000001)) + k;
}

static unsigned make_wire(uint8_t buf[160], unsigned k, uint16_t seq, uint32_t ts)
{
    unsigned count = k % 5, ext = (k / 2) & 1, padding = (k / 4) & 1;
    unsigned offset = 12 + 4 * count;
    unsigned words = (k / 13) % 4;
    unsigned n = offset + (ext ? 4 + 4 * words : 0) + k % 24 + (padding ? 4 : 0);
    for (int i = 0; i < 160; i++)
        buf[i] = k + i * 53;
    buf[0] = 128 | count | ext << 4 | padding << 5;
    buf[1] = (k & 1 ? 128 : 0) | (k % 17 ? 96 : 99);
    AV_WB16(buf + 2, seq);
    AV_WB32(buf + 4, ts);
    AV_WB32(buf + 8, k * 9037U);
    AV_WB16(buf + offset + 2, k % 23 == 0 ? 0xffff : words);
    if (padding)
        buf[n-1] = k % 11 ? 4 : 0xff;
    if (k % 23 == 4)
        n = 12;
    else if (ext && k % 31 == 18)
        n = offset + 2;
    return n;
}

static int run(int checked, int finalize, unsigned k, uint32_t ts, RTPDemuxContext *s,
               AVPacket *pkt, const uint8_t *wire, int n, Capture *c)
{
    capture = c;
    av_bprint_init(&c->logs,512,AV_BPRINT_SIZE_UNLIMITED);
    av_bprint_init(&c->callback,512,AV_BPRINT_SIZE_UNLIMITED);
    pkt->stream_index = 17;
    pkt->pos = 0x468;
    if (k % 8 == 3)
        pkt->pts = 421;
    if (k % 8 == 6)
        pkt->dts = -947;
    static const int allocations[] = { 1, 39, 79, 81, 95, 97 };
    if (k % 5 == 0)
        av_max_alloc(allocations[(k / 5) % FF_ARRAY_ELEMS(allocations)]);
    int ret = 0;
    if (finalize)
        (checked ? vive_rx_finalize : finalize_packet)(s,pkt,ts);
    else
        ret = (checked ? vive_rx_parse_internal : rtp_parse_packet_internal)(s,pkt,wire,n);
    av_max_alloc(INT_MAX);
    return ret;
}

static int compare(int finalize, unsigned k, RTPDemuxContext *a, RTPDemuxContext *b, const uint8_t *buf, int size, uint32_t ts)
{
    AVPacket *pa = av_packet_alloc(), *pb = av_packet_alloc();
    Capture l = { 0 }, r = { 0 };
    int ra = run(0,finalize,k,ts,a,pa,buf,size,&l);
    int rb = run(1,finalize,k,ts,b,pb,buf,size,&r);
    int same = ra == rb && !memcmp(a,b,sizeof(*a)) && equal_packet(pa,pb) &&
               l.calls == r.calls && l.logs.len == r.logs.len && l.callback.len == r.callback.len &&
               !memcmp(l.logs.str,r.logs.str,l.logs.len) && !memcmp(l.callback.str,r.callback.str,l.callback.len);
    if (!same)
        fprintf(stderr,"case %u finalize %d rc %d/%d, state %d; clock %"PRId64"/%"PRId64", side data %d/%d, logs %s/%s\n",
                k,finalize,ra,rb,memcmp(a,b,sizeof(*a)),pa->pts,pb->pts,pa->side_data_elems,pb->side_data_elems,
                l.logs.str,r.logs.str);
    refuse_count += ra < 0;
    stream_count[1] += l.calls;
    stream_count[0] += !!pa->buf;
    av_bprint_finalize(&l.logs,NULL); av_bprint_finalize(&l.callback,NULL);
    av_bprint_finalize(&r.logs,NULL); av_bprint_finalize(&r.callback,NULL);
    capture = NULL;
    av_packet_free(&pa); av_packet_free(&pb);
    return same;
}

int main(void)
{
    AVFormatContext *formats[2] = { avformat_alloc_context(), avformat_alloc_context() };
    unsigned observations = 0;
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(log_event);
    for (int i = 0; i < 2; i++)
        for (int j = 0; j <= i; j++)
            if (!avformat_new_stream(formats[i],NULL))
                return 2;
    static const AVRational scales[] = { {1,90000}, {1,48000}, {1001,30000}, {1,1000000}, {1,1}, {1,INT_MAX} };
    static const unsigned jumps[] = { 0, 1, 2, 2999, 3000, 3001, 0xff9b, 0xff9c, 0xff9d, 0xffff, 0x8000 };
    for (unsigned k = 0; k < 4096; k++) {
        RTPDemuxContext a,b;
        AVFormatContext *fmt = formats[k & 1];
        fmt->streams[0]->time_base = scales[(k / 2) % FF_ARRAY_ELEMS(scales)];
        memset(&a.statistics,0xf7,sizeof(a.statistics)); b.statistics = a.statistics;
        rtp_init_statistics(&a.statistics,k); vive_rx_init_statistics(&b.statistics,k);
        if (memcmp(&a.statistics,&b.statistics,sizeof(a.statistics)))
            return 1;
        observations++;
        init_context(&a,fmt,k); b = a;
        uint16_t seq = a.statistics.max_seq + jumps[k % FF_ARRAY_ELEMS(jumps)];
        a.statistics.bad_seq = b.statistics.bad_seq = k % 7 ? 65537 : seq;
        uint32_t timestamp = k % 19 ? k * 0x12345U + (k & 1 ? 0xffffffed : 0x80000001) : RTP_NOTS_VALUE;
        uint32_t arrival = timestamp + (k & 2 ? 0x80001003U : 0xfffffff3U);
        rtcp_update_jitter(&a.statistics,timestamp,arrival);
        vive_rx_jitter(&b.statistics,timestamp,arrival);
        if (memcmp(&a.statistics,&b.statistics,sizeof(a.statistics)))
            return 1;
        observations++;
        uint8_t payload[160];
        int n = make_wire(payload,k,seq,timestamp);
        if (!compare(0,k,&a,&b,payload,n,timestamp) ||
            !compare(1,k+1,&a,&b,payload,n,timestamp+3))
            return 1;
        observations += 2;
    }
    for (int i = 0; i < 2; i++)
        avformat_free_context(formats[i]);
    printf("%u matching RTP operations, %u raw packets, %u callback payloads, %u error returns, %u SR and %u PRFT side data records\n",
           observations,stream_count[0],stream_count[1],refuse_count,side_counts[0],side_counts[1]);
    return 0;
}
