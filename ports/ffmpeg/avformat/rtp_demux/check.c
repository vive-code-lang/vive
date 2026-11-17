/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#define av_gettime_relative rx_fixture_clock
#include "libavformat/rtpdec.c"
#undef av_gettime_relative

static int64_t now;
int64_t rx_fixture_clock(void) { return now++; }
struct PayloadContext { int pending, calls; };

static void plain_log(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_TRACE)
        vfprintf(stderr, fmt, args);
}

static int handler(AVFormatContext *format, PayloadContext *data, AVStream *st, AVPacket *pkt,
                   uint32_t *stamp, const uint8_t *src, int size, uint16_t seq, int flags)
{
    data->calls++;
    if (!src) {
        if (!data->pending)
            return -1;
        *stamp = 31415;
        return --data->pending;
    }
    if (size && src[0] == 3)
        return AVERROR_INVALIDDATA;
    int rc = av_new_packet(pkt, size);
    if (rc < 0)
        return rc;
    if (size)
        memcpy(pkt->data, src, size);
    pkt->stream_index = st ? st->index : 9;
    if (flags & RTP_FLAG_MARKER)
        pkt->flags |= AV_PKT_FLAG_KEY;
    if (size && src[0] == 1) {
        data->pending = 2;
        return 1;
    }
    if (size && src[0] == 2)
        pkt->pts = 0x123456;
    if (size && src[0] == 4)
        *stamp = RTP_NOTS_VALUE;
    return 0;
}

static void bytes(const uint8_t *src, int size)
{
    for (int i = 0; i < size; i++)
        printf("%02x", src[i]);
}

static void observe(RTPDemuxContext *s, AVPacket *p, PayloadContext *data, int rc, int owned)
{
    RTPStatistics *t = &s->statistics;
    printf(" %d %d %d %d %d %u %u %u %"PRId64" %"PRId64" %d %d %d",
           rc, owned, data->calls, data->pending, p->stream_index, s->seq, s->ssrc, s->base_timestamp,
           p->pts, p->dts, p->flags, s->srtp_enabled, s->prev_ret);
    printf(" stats %u %u %u %u %d %u %u %u %u %u time %u %"PRId64" %"PRId64" %"PRIu64" %"PRId64" %d",
           t->max_seq,t->cycles,t->base_seq,t->bad_seq,t->probation,t->received,t->expected_prior,
           t->received_prior,t->transit,t->jitter,s->timestamp,s->unwrapped_timestamp,s->rtcp_ts_offset,
           s->first_rtcp_ntp_time,s->last_rtcp_reception_time,s->pending_sr);
    printf(" queue %d %"PRId64, s->queue_len, ff_rtp_queued_packet_time(s));
    for (RTPPacket *q = s->queue; q; q = q->next)
        printf(" %u/%d/%"PRId64, q->seq,q->len,q->recvtime);
    printf(" packet ");
    bytes(p->data,p->size);
    for (int i = 0; i < p->side_data_elems; i++) {
        const AVPacketSideData *sd = &p->side_data[i];
        if (sd->type == AV_PKT_DATA_PRFT) {
            const AVProducerReferenceTime *r = (const AVProducerReferenceTime *)sd->data;
            printf(" prft %"PRId64"/%d",r->wallclock,r->flags);
        } else if (sd->type == AV_PKT_DATA_RTCP_SR) {
            const AVRTCPSenderReport *r = (const AVRTCPSenderReport *)sd->data;
            printf(" sr %u/%"PRIu64"/%u/%u/%u",r->ssrc,r->ntp_timestamp,r->rtp_timestamp,
                   r->sender_nb_packets,r->sender_nb_bytes);
        }
    }
    printf(" clock %"PRId64"\n",now);
}

static int history(unsigned seed)
{
    static const RTPDynamicProtocolHandler h = { .parse_packet = handler };
    static const unsigned ahead[] = { 0, 2, 1, 1, 5, 4, 2, 7, 0 };
    const char *suite = "AES_CM_128_HMAC_SHA1_80", *key = "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA";
    AVFormatContext *f = avformat_alloc_context();
    AVPacket *p = av_packet_alloc();
    AVStream *st;
    if (!f || !p || !(st = avformat_new_stream(f, NULL)))
        return 1;
    if (seed & 1)
        avformat_new_stream(f, NULL);
    st->codecpar->codec_id = seed % 3 == 0 ? AV_CODEC_ID_ADPCM_G722 : seed % 3 == 1 ? AV_CODEC_ID_PCM_MULAW : AV_CODEC_ID_H264;
    st->codecpar->sample_rate = seed & 1 ? 8000 : 44100;
    st->codecpar->ch_layout.nb_channels = 1 + seed % 5;
    st->time_base = (AVRational){1, seed & 1 ? 90000 : 8000};
    unsigned no_stream = seed % 11 == 0;
    int capacity = (int)(seed % 8) - 1;
    now = 5000000 + seed * 100000;
    RTPDemuxContext *s = ff_rtp_parse_open(f, no_stream ? NULL : st, 96, capacity);
    if (!s) return 1;
    s->range_start_offset = seed * 0x10000000LL;
    PayloadContext data = {0};
    ff_rtp_parse_set_dynamic_protocol(s,&data,seed % 3 ? &h : NULL);
    SRTPContext protect = {0};
    int secured = seed % 7 == 3;
    if (secured) {
        ff_rtp_parse_set_crypto(s,suite,key);
        if (ff_srtp_set_crypto(&protect,suite,key) < 0)
            return 1;
    }
    printf("open %u %d %d %"PRId64" %d\n", seed,st->codecpar->sample_rate,
           st->codecpar->block_align,st->codecpar->bit_rate,st->codecpar->bits_per_coded_sample);
    for (unsigned i = 0; i < 80; i++) {
        unsigned action = i % 19, len = 19, seq = (65525 + i + ahead[(seed+i)%9]) & 65535;
        uint32_t stamp = 0xffff0000u + i * 3600u;
        uint8_t plain[128] = {0}, *wire = NULL;
        int ret = 0;
        now += 13117 + (i*371+seed)%831;
        av_packet_unref(p);
        p->stream_index = 33;
        plain[0] = 0x80;
        plain[1] = 96 | ((i & 1) << 7);
        AV_WB16(plain+2,seq);
        AV_WB32(plain+4,stamp);
        AV_WB32(plain+8,0x12340+seed);
        plain[12] = i % 5;
        plain[13] = i;
        if (action == 6) plain[1] = 99;
        if (action == 7) plain[0] |= 15;
        if (action == 8) { plain[0] |= 0x10; AV_WB16(plain+14,9); }
        if (action == 9) { plain[0] |= 0x20; plain[len-1] = seed & 1 ? 255 : 3; }
        if (action == 10) { plain[0] |= 0x11; AV_WB16(plain+18,1); len = 29; }
        if (action == 11 && !no_stream) {
            plain[1] = RTCP_SR;
            AV_WB16(plain+2,6);
            AV_WB64(plain+8,UINT64_C(0xabcdf000abcd0000)+(i<<10));
            AV_WB32(plain+16,stamp);
            AV_WB32(plain+20,i);
            AV_WB32(plain+24,i*345);
            len = 28;
        }
        if (action == 12) { plain[1] = RTCP_BYE; AV_WB16(plain+2,2); len = 12; }
        if (action == 13) { plain[0] = 0x40; len = 8; }
        if (action == 16) { plain[1] = RTCP_SR; AV_WB16(plain+2,1); len = 12; }
        if (action == 17) AV_WB16(plain+2,32000+i);
        if (action == 18 && i > 38) {
            ff_rtp_reset_packet_queue(s);
        } else if (action == 3 || action == 15) {
            ret = ff_rtp_parse_packet(s,p,NULL,0);
        } else {
            wire = av_mallocz(len+AV_INPUT_BUFFER_PADDING_SIZE+32);
            if (!wire) return 1;
            if (secured && len >= 12) {
                int encrypted = ff_srtp_encrypt(&protect,plain,len,wire,len+32);
                if (encrypted <= 0) memcpy(wire,plain,len);
                else { len = encrypted; if (action == 2) wire[len-1] ^= 1; }
            } else memcpy(wire,plain,len);
            if (action == 4 && (seed & 1)) av_max_alloc(1);
            ret = ff_rtp_parse_packet(s,p,&wire,len);
            av_max_alloc(INT_MAX);
        }
        printf("event %u/%u",seed,i);
        observe(s,p,&data,ret,wire != NULL);
        av_free(wire);
    }
    ff_srtp_free(&protect);
    ff_rtp_parse_close(s);
    av_packet_free(&p);
    avformat_free_context(f);
    return 0;
}

static int attribute(AVFormatContext *s, AVStream *st, PayloadContext *p, const char *name, const char *value)
{
    printf(" %s=%s", name,value);
    if (!strcmp(name,"unimplemented")) return AVERROR_PATCHWELCOME;
    if (!strcmp(name,"refuse")) return AVERROR_INVALIDDATA;
    return 0;
}

static int services(void)
{
    static const char *lines[] = {
        "", "   ", "  96 ", "96 name=alpha;unimplemented=1;last=2", "98 refuse=1;last=2",
        "  01    first=1; other = a,b;flag;flag2;end=", "96\tunknown=word",
    };
    static const char *names[] = { "H265","h264","MPEG4-GENERIC","spEEx","L24","", "missing" };
    for (unsigned type = 0; type < 4; type++) {
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(names); i++) {
            const RTPDynamicProtocolHandler *h = ff_rtp_handler_find_by_name(names[i],type);
            printf("name %u %s %d\n",type,names[i],h ? (int)h->codec_id : -1);
        }
        for (int id = 0; id < 128; id++) {
            const RTPDynamicProtocolHandler *h = ff_rtp_handler_find_by_id(id,type);
            printf("id %u %d %d\n",type,id,h ? (int)h->codec_id : -1);
        }
    }
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(lines); i++) {
        for (int fail = 0; fail < 2; fail++) {
            printf("fmtp %u/%d",i,fail);
            if (fail) av_max_alloc(1);
            int status = ff_parse_fmtp(NULL,NULL,NULL,lines[i],attribute);
            av_max_alloc(INT_MAX);
            printf(" -> %d\n",status);
        }
    }
    for (int fail = 0; fail < 2; fail++) {
        AVIOContext *pb;
        AVPacket *pkt = av_packet_alloc();
        if (!pkt || avio_open_dyn_buf(&pb) < 0) return 1;
        avio_write(pb,(const uint8_t *)"packet",6);
        if (fail) av_max_alloc(1);
        int ret = ff_rtp_finalize_packet(pkt,&pb,7);
        av_max_alloc(INT_MAX);
        printf("finalize %d %d %d %d %d ",fail,ret,pkt->stream_index,pkt->size,pb==NULL);
        if (pkt->data) bytes(pkt->data,pkt->size);
        putchar('\n');
        av_packet_free(&pkt);
    }
    av_max_alloc(1);
    RTPDemuxContext *none = ff_rtp_parse_open(NULL,NULL,0,0);
    av_max_alloc(INT_MAX);
    printf("open refusal %d\n", none == NULL);
    return 0;
}

int main(void)
{
    av_log_set_callback(plain_log);
    av_log_set_level(AV_LOG_TRACE);
    if (services()) return 1;
    for (unsigned seed = 0; seed < 96; seed++)
        if (history(seed)) return 1;
    return ferror(stdout) || ferror(stderr);
}
