/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavutil/bprint.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/time.h"
#include "libavformat/url.h"

typedef struct Observation {
    AVBPrint wire, logs;
    int64_t clock;
    unsigned reads, requests, writes;
    int refuse_write;
} Observation;

static Observation *obs;

static int64_t input_time(void)
{
    return obs->clock + 37 * obs->reads++;
}

#define av_gettime_relative input_time
#include "libavformat/rtpdec.c"
#include <rtp_rx_rtcp_adapter.h>
#undef av_gettime_relative

static void log_event(void *ctx, int level, const char *format, va_list args)
{
    if (obs)
        av_vbprintf(&obs->logs, format, args);
}

static int observe_data(void *ptr, const uint8_t *data, int len)
{
    uint8_t tag[4];
    AV_WB32(tag, len);
    av_bprint_append_data(&obs->wire, (const char *)tag, 4);
    av_bprint_append_data(&obs->wire, (const char *)data, len);
    obs->writes++;
    return obs->refuse_write ? AVERROR(EIO) : len;
}

static int wire_write(URLContext *url, const uint8_t *data, int len)
{
    return observe_data(NULL, data, len);
}

static int wants_picture(PayloadContext *payload)
{
    obs->requests++;
    return (int)(uintptr_t)payload;
}

static const URLProtocol sink = { .name = "rtcp-test", .url_write = wire_write };
static const RTPDynamicProtocolHandler handler = { .need_keyframe = wants_picture };
static const RTPDynamicProtocolHandler no_request;

static void initialize(RTPDemuxContext *s, RTPPacket queue[20], unsigned k)
{
    memset(s, 0, sizeof(*s));
    s->ssrc = k & 1 ? UINT32_MAX : k * 7919U;
    s->base_timestamp = k % 3 ? 0xf0000000U + k : 0;
    s->pending_sr = k & 1;
    s->first_rtcp_ntp_time = k % 3 ? AV_NOPTS_VALUE : UINT64_C(0x1234567812345678);
    s->last_sr.ntp_timestamp = k & 1 ? AV_NOPTS_VALUE : UINT64_C(0x1abcdcba183d7abc);
    s->last_rtcp_reception_time = (int64_t)k * 37 - 8204;
    s->rtcp_ts_offset = 1500 - (int)k;
    memset(s->hostname, 'a' + k % 26, (k * 7) % sizeof(s->hostname));
    s->octet_count = 0xffff0000U + k * 9203;
    const uint32_t deltas[] = { 0, 279998, 279999, 280000, 0x33333332, UINT32_MAX };
    s->last_octet_count = s->octet_count - deltas[k % FF_ARRAY_ELEMS(deltas)];
    s->statistics.max_seq = k * 113;
    s->statistics.cycles = (k % 11) << 24;
    s->statistics.base_seq = k * 13;
    uint32_t expected = s->statistics.cycles + s->statistics.max_seq - s->statistics.base_seq;
    const int losses[] = { 0, -30, 1, 254, 256, 0xffffff, 0x1000000 };
    s->statistics.received = expected - losses[k % FF_ARRAY_ELEMS(losses)];
    s->statistics.received_prior = k & 1 ? s->statistics.received : s->statistics.received - k;
    s->statistics.expected_prior = k % 3 ? expected - k % 997 : expected;
    s->statistics.jitter = k * 4583U;
    s->seq = k & 2 ? 65527 + k % 12 : k * 13;
    s->handler = k % 7 == 0 ? NULL : k % 7 == 1 ? &no_request : &handler;
    s->dynamic_protocol_context = (PayloadContext *)(uintptr_t)(k % 3);
    uint16_t seq = s->seq;
    int size = k % 21;
    for (int i = 0; i < size; i++) {
        seq += (k + i * 3) % 7;
        queue[i] = (RTPPacket){ .seq = seq, .next = i + 1 < size ? &queue[i+1] : NULL };
    }
    s->queue = size ? queue : NULL;
    s->queue_len = size;
    const int64_t feedback[] = { 0, 1, 199999, 200000, 200001, 1000000, -300000 };
    s->last_feedback_time = feedback[k % FF_ARRAY_ELEMS(feedback)];
}

static int run_one(int candidate, unsigned k, unsigned op, RTPDemuxContext *s,
                   Observation *capture, const uint8_t *payload, int len)
{
    static const int counts[] = { -1, 0, 1, 2, 279999, 280000, 280001, INT_MAX };
    const int mode = k % 4;
    int ret = 0;
    obs = capture;
    const int64_t clocks[] = { 0, 1, 200000, 399999, 400000, 400001, 700000, -42, UINT32_MAX };
    obs->clock = clocks[(k / 4) % FF_ARRAY_ELEMS(clocks)];
    obs->refuse_write = (k / 8) % 3 == 2;
    av_bprint_init(&obs->wire, 512, AV_BPRINT_SIZE_UNLIMITED);
    av_bprint_init(&obs->logs, 512, AV_BPRINT_SIZE_UNLIMITED);
    URLContext url = { .prot = &sink, .flags = AVIO_FLAG_WRITE, .is_connected = 1 };
    URLContext *fd = mode & 2 ? &url : NULL;
    const int cap = 1 + k % 31;
    AVIOContext *pb = avio_alloc_context(av_malloc(cap), cap, 1, NULL, NULL, observe_data, NULL);
    if (!pb || !pb->buffer)
        abort();
    pb->direct = (k / 7) & 1;
    AVIOContext *supplied = mode & 1 ? pb : NULL;
    if (k % 13 == 0)
        av_max_alloc(1);
    switch (op) {
    case 0:
        ret = candidate ? vive_rx_rtcp_parse(s, payload, len) : rtcp_parse_packet(s, payload, len);
        break;
    case 1:
        ret = (candidate ? vive_rx_send_rr : ff_rtp_check_and_send_back_rr)
                  (s, fd, supplied, counts[(k / 3) % FF_ARRAY_ELEMS(counts)]);
        break;
    case 2:
        ret = (candidate ? vive_rx_feedback : ff_rtp_send_rtcp_feedback)(s, fd, supplied);
        break;
    case 3:
        (candidate ? vive_rx_punch : ff_rtp_send_punch_packets)(&url);
        break;
    }
    av_max_alloc(INT_MAX);
    av_freep(&pb->buffer);
    avio_context_free(&pb);
    return ret;
}

static int compare(unsigned k, unsigned op, RTPDemuxContext *a, RTPDemuxContext *b,
                   const uint8_t *buf, int len)
{
    Observation left = { 0 }, right = { 0 };
    int ra = run_one(0, k, op, a, &left, buf, len);
    int rb = run_one(1, k, op, b, &right, buf, len);
    int equal = ra == rb && !memcmp(a,b,sizeof(*a)) && left.reads == right.reads &&
                left.requests == right.requests && left.writes == right.writes &&
                left.wire.len == right.wire.len && left.logs.len == right.logs.len &&
                !memcmp(left.wire.str,right.wire.str,left.wire.len) &&
                !memcmp(left.logs.str,right.logs.str,left.logs.len);
    if (!equal)
        fprintf(stderr, "case %u op %u rc %d/%d state %d clocks %u/%u requests %u/%u writes %u/%u, wire %u/%u, logs %s/%s\n",
                k,op,ra,rb,memcmp(a,b,sizeof(*a)),left.reads,right.reads,left.requests,right.requests,
                left.writes,right.writes,left.wire.len,right.wire.len,left.logs.str,right.logs.str);
    av_bprint_finalize(&left.wire,NULL); av_bprint_finalize(&right.wire,NULL);
    av_bprint_finalize(&left.logs,NULL); av_bprint_finalize(&right.logs,NULL);
    obs = NULL;
    return equal;
}

int main(void)
{
    unsigned samples = 0;
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(log_event);
    for (unsigned k = 0; k < 2048; k++) {
        RTPDemuxContext a, b;
        RTPPacket queue[20];
        initialize(&a,queue,k);
        b = a;
        uint8_t wire[88] = { 0 };
        unsigned pos = 0;
        for (unsigned i = 0; i < 3; i++) {
            static const int types[] = { RTCP_SR, RTCP_SR, RTCP_SDES, RTCP_BYE, 144 };
            unsigned type = types[(k + i) % FF_ARRAY_ELEMS(types)];
            int size = 28;
            wire[pos] = 128 + i;
            wire[pos+1] = type;
            AV_WB16(wire+pos+2, (k & 31) == 1 ? 0 : (k & 31) == 0 ? 0xffff : 6);
            for (unsigned b = 4; b < size; b++)
                wire[pos+b] = k + i * 37 + b * 7;
            pos += size;
        }
        for (unsigned op = 0; op < 4; op++) {
            if (!compare(k,op,&a,&b,wire,(k & 1) ? pos : k % (pos+1)))
                return 1;
            samples++;
        }
        /* An SR can affect delay/feedback accounting on the next call. */
        if (!compare(k + 1,1,&a,&b,wire,0) || !compare(k + 1,2,&a,&b,wire,0))
            return 1;
        samples += 2;
    }
    printf("%u matching RTCP operations across 2048 receiver histories\n", samples);
    return 0;
}
