/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFViveRtpOpen {
    AVFormatContext *format;
    AVStream *stream;
} FFViveRtpOpen;

bool ff_vive_rs_entry(uint64_t job, uint64_t index, uint64_t *value, uint64_t *media,
                      uint64_t *id, uint64_t *equal)
{
    const RTPDynamicProtocolHandler *h = rtp_dynamic_protocol_handler_list[index];
    const char *name = (const char *)(uintptr_t)job;
    *value = (uintptr_t)h;
    *media = h ? (uint32_t)h->codec_type : 0;
    *id = h ? (uint32_t)h->static_payload_id : 0;
    *equal = h && h->enc_name && name && !av_strcasecmp(name, h->enc_name);
    return true;
}

const RTPDynamicProtocolHandler *ff_rtp_handler_find_by_name(const char *name, enum AVMediaType media)
{
    uint64_t handle;
    return vive_rtp_demux_find((uintptr_t)name, (uint32_t)media, 0, 1, &handle) ?
           (const RTPDynamicProtocolHandler *)(uintptr_t)handle : NULL;
}

const RTPDynamicProtocolHandler *ff_rtp_handler_find_by_id(int id, enum AVMediaType media)
{
    uint64_t handle;
    return vive_rtp_demux_find(0, (uint32_t)media, (uint32_t)id, 0, &handle) ?
           (const RTPDynamicProtocolHandler *)(uintptr_t)handle : NULL;
}

bool ff_vive_rs_alloc(uint64_t job, uint64_t *ctx)
{
    *ctx = (uintptr_t)av_mallocz(sizeof(RTPDemuxContext));
    return true;
}

bool ff_vive_rs_init(uint64_t job, uint64_t ctx, uint64_t payload, uint64_t queue, uint64_t ntp)
{
    FFViveRtpOpen *j = (void *)(uintptr_t)job;
    RTPDemuxContext *s = rq_context(ctx);
    s->ic = j->format;
    s->st = j->stream;
    s->queue_size = (int32_t)queue;
    s->payload_type = (int32_t)payload;
    s->last_sr.ntp_timestamp = s->first_rtcp_ntp_time = ntp;
    av_log(s->ic, AV_LOG_VERBOSE, "setting jitter buffer size to %d\n", s->queue_size);
    return true;
}

bool ff_vive_rs_stats(uint64_t ctx, uint64_t base)
{
    vive_rx_init_statistics(&rq_context(ctx)->statistics, base);
    return true;
}

bool ff_vive_rs_params(uint64_t ctx, uint64_t *present, uint64_t *codec, uint64_t *g722, uint64_t *mulaw,
                       uint64_t *channels, uint64_t *rate)
{
    AVStream *st = rq_context(ctx)->st;
    *present = st != NULL;
    *codec = st ? st->codecpar->codec_id : AV_CODEC_ID_NONE;
    *channels = st ? st->codecpar->ch_layout.nb_channels : 0;
    *rate = st ? st->codecpar->sample_rate : 0;
    *g722 = AV_CODEC_ID_ADPCM_G722;
    *mulaw = AV_CODEC_ID_PCM_MULAW;
    return true;
}

bool ff_vive_rs_rate(uint64_t ctx, uint64_t rate)
{
    rq_context(ctx)->st->codecpar->sample_rate = rate;
    return true;
}

bool ff_vive_rs_bits(uint64_t codec, uint64_t *bits)
{
    *bits = av_get_bits_per_sample(codec);
    return true;
}

bool ff_vive_rs_pcm(uint64_t ctx, uint64_t bits, uint64_t align, uint64_t bitrate)
{
    AVCodecParameters *p = rq_context(ctx)->st->codecpar;
    p->bits_per_coded_sample = bits;
    p->block_align = align;
    p->bit_rate = bitrate;
    return true;
}

bool ff_vive_rs_hostname(uint64_t ctx)
{
    RTPDemuxContext *s = rq_context(ctx);
    gethostname(s->hostname, sizeof(s->hostname));
    return true;
}

RTPDemuxContext *ff_rtp_parse_open(AVFormatContext *format, AVStream *st, int payload, int queue)
{
    FFViveRtpOpen j = {format, st};
    uint64_t handle;
    return vive_rtp_demux_open((uintptr_t)&j, (uint32_t)payload, (uint32_t)queue, &handle) ?
           (RTPDemuxContext *)(uintptr_t)handle : NULL;
}

void ff_rtp_parse_set_dynamic_protocol(RTPDemuxContext *s, PayloadContext *data,
                                       const RTPDynamicProtocolHandler *handler)
{
    s->dynamic_protocol_context = data;
    s->handler = handler;
}

typedef struct FFViveRtpCrypto { RTPDemuxContext *s; const char *suite, *params; } FFViveRtpCrypto;

bool ff_vive_rs_crypto(uint64_t job, uint64_t *status)
{
    FFViveRtpCrypto *j = (void *)(uintptr_t)job;
    *status = (uint32_t)ff_srtp_set_crypto(&j->s->srtp, j->suite, j->params);
    return true;
}

bool ff_vive_rs_enable_crypto(uint64_t job)
{
    FFViveRtpCrypto *j = (void *)(uintptr_t)job;
    j->s->srtp_enabled = 1;
    return true;
}

void ff_rtp_parse_set_crypto(RTPDemuxContext *s, const char *suite, const char *params)
{
    FFViveRtpCrypto j = {s, suite, params};
    vive_rtp_demux_crypto((uintptr_t)&j);
}

bool ff_vive_rs_reset(uint64_t ctx) { return vive_rtp_demux_reset(ctx); }
bool ff_vive_rs_free_crypto(uint64_t ctx) { ff_srtp_free(&rq_context(ctx)->srtp); return true; }
bool ff_vive_rs_free(uint64_t ctx) { av_free(rq_context(ctx)); return true; }

void ff_rtp_parse_close(RTPDemuxContext *s)
{
    vive_rtp_demux_close((uintptr_t)s);
}

typedef int FFViveRtpAttribute(AVFormatContext *, AVStream *, PayloadContext *, const char *, const char *);
typedef struct FFViveRtpFmtp {
    AVFormatContext *s;
    AVStream *stream;
    PayloadContext *data;
    const char *line, *cursor;
    FFViveRtpAttribute *parse;
    char attr[256], *value;
    int size;
} FFViveRtpFmtp;

bool ff_vive_rs_alloc_fmtp(uint64_t job, uint64_t size, uint64_t *status)
{
    FFViveRtpFmtp *j = (void *)(uintptr_t)job;
    j->size = size;
    j->value = av_malloc(size);
    if (!j->value)
        av_log(j->s, AV_LOG_ERROR, "Failed to allocate data for FMTP.\n");
    *status = j->value ? 0 : (uint32_t)AVERROR(ENOMEM);
    return true;
}
bool ff_vive_rs_text(uint64_t job, uint64_t at)
{
    FFViveRtpFmtp *j = (void *)(uintptr_t)job;
    j->cursor = j->line + at;
    return true;
}
bool ff_vive_rs_next(uint64_t job, uint64_t *available)
{
    FFViveRtpFmtp *j = (void *)(uintptr_t)job;
    *available = ff_rtsp_next_attr_and_value(&j->cursor, j->attr, sizeof(j->attr), j->value, j->size);
    return true;
}
bool ff_vive_rs_apply(uint64_t job, uint64_t *status, uint64_t *unsupported)
{
    FFViveRtpFmtp *j = (void *)(uintptr_t)job;
    *status = (uint32_t)j->parse(j->s, j->stream, j->data, j->attr, j->value);
    *unsupported = (uint32_t)AVERROR_PATCHWELCOME;
    return true;
}
bool ff_vive_rs_free_fmtp(uint64_t job)
{
    FFViveRtpFmtp *j = (void *)(uintptr_t)job;
    av_free(j->value);
    return true;
}

int ff_parse_fmtp(AVFormatContext *s, AVStream *st, PayloadContext *data, const char *line, FFViveRtpAttribute *parse)
{
    FFViveRtpFmtp j = { .s = s, .stream = st, .data = data, .line = line, .parse = parse };
    uint64_t status;
    return vive_rtp_demux_fmtp((const uint8_t *)line, strlen(line), (uintptr_t)&j, &status) ? (int32_t)status : AVERROR_BUG;
}

typedef struct FFViveRtpBuffer { AVPacket *pkt; AVIOContext **buffer; } FFViveRtpBuffer;

bool ff_vive_rs_unref(uint64_t job)
{
    FFViveRtpBuffer *j = (void *)(uintptr_t)job;
    av_packet_unref(j->pkt);
    return true;
}
bool ff_vive_rs_close_bytes(uint64_t job, uint64_t stream)
{
    FFViveRtpBuffer *j = (void *)(uintptr_t)job;
    j->pkt->size = avio_close_dyn_buf(*j->buffer, &j->pkt->data);
    j->pkt->stream_index = (int32_t)stream;
    *j->buffer = NULL;
    return true;
}
bool ff_vive_rs_wrap(uint64_t job, uint64_t *status, uint64_t *size)
{
    FFViveRtpBuffer *j = (void *)(uintptr_t)job;
    *status = (uint32_t)av_packet_from_data(j->pkt, j->pkt->data, j->pkt->size);
    *size = (uint32_t)j->pkt->size;
    return true;
}
bool ff_vive_rs_free_bytes(uint64_t job)
{
    FFViveRtpBuffer *j = (void *)(uintptr_t)job;
    av_freep(&j->pkt->data);
    return true;
}
int ff_rtp_finalize_packet(AVPacket *pkt, AVIOContext **buffer, int stream_idx)
{
    FFViveRtpBuffer j = {pkt, buffer};
    uint64_t result;
    return vive_rtp_demux_finalize_buffer((uintptr_t)&j, (uint32_t)stream_idx, &result) ? (int32_t)result : AVERROR_BUG;
}
