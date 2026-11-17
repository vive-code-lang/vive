/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtp.h>

typedef struct ViveRTPSetup {
    char hostname[256], path[1024], url[1024];
    char *fec_protocol;
    AVDictionary *fec_opts;
} ViveRTPSetup;

typedef struct ViveRTPURL {
    URLContext *h;
    const char *uri;
    ViveRTPSetup *setup;
    const uint8_t *src;
    uint8_t *dst;
    int size;
} ViveRTPURL;

#define RTP_JOB ((ViveRTPURL *)(uintptr_t)ref)
#define RTP_CONTEXT ((RTPContext *)RTP_JOB->h->priv_data)

static URLContext **rtp_child(RTPContext *s, uint64_t channel)
{
    URLContext **children[] = { &s->rtp_hd, &s->rtcp_hd, &s->fec_hd };
    return children[channel];
}
static int *rtp_port(RTPContext *s, uint64_t which)
{
    int *ports[] = { &s->local_rtpport, &s->local_rtcpport, &s->rtcp_port };
    return ports[which];
}
bool ff_vive_rtp_get_port(uint64_t ref, uint64_t which, uint64_t *port)
{
    *port = *rtp_port(RTP_CONTEXT, which);
    return true;
}
bool ff_vive_rtp_save_port(uint64_t ref, uint64_t which, uint64_t port)
{
    *rtp_port(RTP_CONTEXT, which) = port;
    return true;
}
bool ff_vive_rtp_apply_query(uint64_t ref, uint64_t at, uint64_t *status)
{
    *status = ff_parse_opts_from_query_string(RTP_CONTEXT, RTP_JOB->uri + at, 1);
    return true;
}
bool ff_vive_rtp_parameters(uint64_t ref, uint64_t *timeout, uint64_t *inc, uint64_t *exc, uint64_t *fec)
{
    RTPContext *s = RTP_CONTEXT;
    *timeout = s->rw_timeout;
    *inc = s->sources != NULL;
    *exc = s->block != NULL;
    *fec = s->fec_options_str != NULL;
    return true;
}
bool ff_vive_rtp_timeout(uint64_t ref, uint64_t timeout)
{
    RTP_JOB->h->rw_timeout = timeout;
    return true;
}
bool ff_vive_rtp_filter(uint64_t ref, uint64_t exclude, uint64_t *status)
{
    RTPContext *s = RTP_CONTEXT;
    *status = exclude ? ff_ip_parse_blocks(RTP_JOB->h, s->block, &s->filters)
                      : ff_ip_parse_sources(RTP_JOB->h, s->sources, &s->filters);
    return true;
}
bool ff_vive_rtp_prepare_fec(uint64_t ref, uint64_t *status)
{
    RTPContext *s = RTP_CONTEXT;
    uint8_t token[8];
    return vive_url_rtp_fec(ref, (const uint8_t *)s->fec_options_str, strlen(s->fec_options_str),
                            token, sizeof(token), s->ttl, AVERROR(EINVAL), status);
}
bool ff_vive_rtp_fec_token(uint64_t ref, uint8_t *token, size_t cap, uint64_t *size)
{
    const char *p = RTP_CONTEXT->fec_options_str;
    RTP_JOB->setup->fec_protocol = av_get_token(&p, "=");
    *size = RTP_JOB->setup->fec_protocol ? (int64_t)av_strlcpy((char *)token, RTP_JOB->setup->fec_protocol, cap) : -1;
    return true;
}
bool ff_vive_rtp_fec_dictionary(uint64_t ref, uint64_t at, uint64_t *status)
{
    *status = av_dict_parse_string(&RTP_JOB->setup->fec_opts, RTP_CONTEXT->fec_options_str + at, "=", ":", 0);
    return true;
}
bool ff_vive_rtp_fec_ttl(uint64_t ref)
{
    av_dict_set_int(&RTP_JOB->setup->fec_opts, "ttl", RTP_CONTEXT->ttl, 0);
    return true;
}
bool ff_vive_rtp_free_options(uint64_t ref)
{
    av_freep(&RTP_JOB->setup->fec_protocol);
    av_dict_free(&RTP_JOB->setup->fec_opts);
    return true;
}
bool ff_vive_rtp_remote_option(uint64_t ref, uint64_t at, uint64_t *found, uint64_t *port)
{
    ViveRTPURL *q = RTP_JOB;
    *found = av_find_info_tag(q->setup->url, sizeof(q->setup->url), "rtcpport", q->uri + at);
    *port = *found ? (int)strtol(q->setup->url, NULL, 10) : 0;
    return true;
}
bool ff_vive_rtp_retarget(uint64_t ref, uint64_t channel, uint64_t port)
{
    ViveRTPURL *q = RTP_JOB;
    ff_url_join(q->setup->url, sizeof(q->setup->url), "udp", NULL, q->setup->hostname, (int)port, "%s", q->setup->path);
    ff_udp_set_remote_url(*rtp_child(RTP_CONTEXT, channel), q->setup->url);
    return true;
}
bool ff_vive_rtp_open_child(uint64_t ref, uint64_t channel, uint64_t port, uint64_t local,
                            uint64_t flags, uint64_t *status)
{
    ViveRTPURL *q = RTP_JOB;
    RTPContext *s = RTP_CONTEXT;
    const char *sources = s->sources ? s->sources : "", *blocks = s->block ? s->block : "";
    const char *address = s->localaddr ? s->localaddr : "";
    ff_url_join(q->setup->url, sizeof(q->setup->url), channel == 2 ? q->setup->fec_protocol : "udp", NULL, q->setup->hostname, (int)port, NULL);
    if (channel < 2 && !vive_url_rtp_udp_query((uint8_t *)q->setup->url, sizeof(q->setup->url), strlen(q->setup->url), local,
            s->ttl, s->buffer_size, s->pkt_size, s->connect, s->dscp, (const uint8_t *)sources, strlen(sources),
            (const uint8_t *)blocks, strlen(blocks), (const uint8_t *)address, strlen(address)))
        return false;
    *status = ffurl_open_whitelist(rtp_child(s, channel), q->setup->url, flags, &q->h->interrupt_callback,
                                   channel == 2 ? &q->setup->fec_opts : NULL, q->h->protocol_whitelist,
                                   q->h->protocol_blacklist, q->h);
    return true;
}
bool ff_vive_rtp_bound_port(uint64_t ref, uint64_t *port)
{
    *port = ff_udp_get_local_port(RTP_CONTEXT->rtp_hd);
    return true;
}
bool ff_vive_rtp_handles(uint64_t ref)
{
    RTPContext *s = RTP_CONTEXT;
    s->rtp_fd = ffurl_get_file_handle(s->rtp_hd);
    s->rtcp_fd = ffurl_get_file_handle(s->rtcp_hd);
    RTP_JOB->h->max_packet_size = s->rtp_hd->max_packet_size;
    RTP_JOB->h->is_streamed = 1;
    return true;
}
bool ff_vive_rtp_close_child(uint64_t ref, uint64_t channel)
{
    ffurl_closep(rtp_child(RTP_CONTEXT, channel));
    return true;
}
bool ff_vive_rtp_clear_filters(uint64_t ref)
{
    ff_ip_reset_filters(&RTP_CONTEXT->filters);
    return true;
}
bool ff_vive_rtp_notice(uint64_t ref, uint64_t kind)
{
    URLContext *h = RTP_JOB->h;
    switch (kind) {
    case 0: av_log(h, AV_LOG_ERROR, "Failed to parse the FEC protocol value\n"); break;
    case 1: av_log(h, AV_LOG_ERROR, "Unsupported FEC protocol %s\n", RTP_JOB->setup->fec_protocol); break;
    case 2: av_log(h, AV_LOG_ERROR, "Failed to parse the FEC options\n"); break;
    case 3: av_log(h, AV_LOG_WARNING, "Data doesn't look like RTP packets, make sure the RTP muxer is used\n"); break;
    case 4: av_log(h, AV_LOG_ERROR, "Unable to send packet to source, no packets received yet\n"); break;
    case 5: av_log(h, AV_LOG_INFO, "Not received any RTP packets yet, inferring peer port from the RTCP port\n"); break;
    case 6: av_log(h, AV_LOG_INFO, "Not received any RTCP packets yet, inferring peer port from the RTP port\n"); break;
    case 7: av_log(h, AV_LOG_ERROR, "Failed to send FEC\n"); break;
    }
    return true;
}

bool ff_vive_rtp_interrupted(uint64_t ref, uint64_t *yes)
{
    *yes = ff_check_interrupt(&RTP_JOB->h->interrupt_callback);
    return true;
}
bool ff_vive_rtp_poll(uint64_t ref, uint64_t delay, uint64_t *status, uint64_t *ready)
{
    RTPContext *s = RTP_CONTEXT;
    struct pollfd p[] = {{s->rtp_fd, POLLIN, 0}, {s->rtcp_fd, POLLIN, 0}};
    int n = poll(p, 2, delay);
    *status = n < 0 ? ff_neterrno() : n;
    *ready = !!(p[0].revents & POLLIN) | (!!(p[1].revents & POLLIN) << 1);
    return true;
}
static struct sockaddr_storage *rtp_source(RTPContext *s, uint64_t control)
{
    return control ? &s->last_rtcp_source : &s->last_rtp_source;
}
static socklen_t *rtp_source_length(RTPContext *s, uint64_t control)
{
    return control ? &s->last_rtcp_source_len : &s->last_rtp_source_len;
}
static int rtp_descriptor(RTPContext *s, uint64_t control)
{
    return control ? s->rtcp_fd : s->rtp_fd;
}
bool ff_vive_rtp_receive(uint64_t ref, uint64_t control, uint64_t *status)
{
    RTPContext *s = RTP_CONTEXT;
    struct sockaddr_storage *source = rtp_source(s, control);
    socklen_t *len = rtp_source_length(s, control);
    int n;
    *len = sizeof(*source);
    n = recvfrom(rtp_descriptor(s, control), RTP_JOB->dst, RTP_JOB->size, 0, (struct sockaddr *)source, len);
    *status = n < 0 ? ff_neterrno() : n;
    return true;
}
bool ff_vive_rtp_filtered(uint64_t ref, uint64_t control, uint64_t *yes)
{
    *yes = ff_ip_check_source_lists(rtp_source(RTP_CONTEXT, control), &RTP_CONTEXT->filters);
    return true;
}
bool ff_vive_rtp_peer_mask(uint64_t ref, uint64_t *known)
{
    RTPContext *s = RTP_CONTEXT;
    *known = !!s->last_rtp_source.ss_family | (!!s->last_rtcp_source.ss_family << 1);
    return true;
}
bool ff_vive_rtp_wait_write(uint64_t ref, uint64_t control, uint64_t *status)
{
    *status = ff_network_wait_fd(rtp_descriptor(RTP_CONTEXT, control), 1);
    return true;
}
bool ff_vive_rtp_sendto(uint64_t ref, uint64_t control, uint64_t peer, uint64_t delta, uint64_t *status)
{
    RTPContext *s = RTP_CONTEXT;
    struct sockaddr_storage *target = rtp_source(s, peer), copy;
    int n;
    if (delta) {
        copy = *target;
        set_port(&copy, get_port(target) + (int)delta);
        target = &copy;
    }
    n = sendto(rtp_descriptor(s, control), RTP_JOB->src, RTP_JOB->size, 0,
               (struct sockaddr *)target, *rtp_source_length(s, peer));
    *status = n < 0 ? ff_neterrno() : n;
    return true;
}
bool ff_vive_rtp_write_child(uint64_t ref, uint64_t channel, uint64_t *status)
{
    *status = ffurl_write(*rtp_child(RTP_CONTEXT, channel), RTP_JOB->src, RTP_JOB->size);
    return true;
}
static int rtp_uri(ViveRTPURL *q)
{
    int port;
    av_url_split(NULL, 0, NULL, 0, q->setup->hostname, sizeof(q->setup->hostname), &port, q->setup->path, sizeof(q->setup->path), q->uri);
    return port;
}
int ff_rtp_set_remote_url(URLContext *h, const char *uri)
{
    ViveRTPSetup setup = { 0 };
    ViveRTPURL q = { .h = h, .uri = uri, .setup = &setup };
    return vive_url_rtp_set_remote((uintptr_t)&q, (const uint8_t *)uri, strlen(uri), rtp_uri(&q)) ? 0 : AVERROR_BUG;
}
static int rtp_open(URLContext *h, const char *uri, int flags)
{
    ViveRTPSetup setup = { 0 };
    ViveRTPURL q = { .h = h, .uri = uri, .setup = &setup };
    uint64_t status;
    return vive_url_rtp_open((uintptr_t)&q, (const uint8_t *)uri, strlen(uri), rtp_uri(&q), flags, AVIO_FLAG_WRITE,
                             AVERROR(EADDRINUSE), &status) ? (int)status : AVERROR_BUG;
}
static int rtp_read(URLContext *h, uint8_t *buf, int size)
{
    ViveRTPURL q = { .h = h, .dst = buf, .size = size };
    uint64_t status;
    return vive_url_rtp_read((uintptr_t)&q, h->flags & AVIO_FLAG_NONBLOCK, h->rw_timeout, POLLING_TIME,
        AVERROR(EAGAIN), AVERROR(EINTR), AVERROR(EIO), AVERROR(ETIMEDOUT), AVERROR_EXIT, &status)
        ? (int)status : AVERROR_BUG;
}
static int rtp_write(URLContext *h, const uint8_t *buf, int size)
{
    ViveRTPURL q = { .h = h, .src = buf, .size = size };
    RTPContext *s = h->priv_data;
    uint64_t status;
    return vive_url_rtp_write((uintptr_t)&q, buf, FFMAX(size, 0), s->write_to_source, h->flags & AVIO_FLAG_NONBLOCK,
                              s->fec_hd != NULL, AVERROR(EINVAL), &status) ? (int)status : AVERROR_BUG;
}
static int rtp_close(URLContext *h)
{
    ViveRTPURL q = { .h = h };
    return vive_url_rtp_close((uintptr_t)&q) ? 0 : AVERROR_BUG;
}
