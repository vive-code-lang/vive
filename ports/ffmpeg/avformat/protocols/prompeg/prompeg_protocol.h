/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_prompeg.h>

typedef struct ViveFEC {
    URLContext *h;
    const char *hostname;
    int base_port, flags;
    AVDictionary *options;
    const uint8_t *src;
    int size;
} ViveFEC;
#define FEC_JOB ((ViveFEC *)(uintptr_t)ref)
#define FEC_CONTEXT ((PrompegContext *)FEC_JOB->h->priv_data)

bool ff_vive_prompeg_ttl(uint64_t ref, uint64_t ttl)
{
    av_dict_set_int(&FEC_JOB->options, "ttl", ttl, 0);
    return true;
}
bool ff_vive_prompeg_open(uint64_t ref, uint64_t row, uint64_t port, uint64_t *status)
{
    ViveFEC *q = FEC_JOB;
    char url[1024];
    ff_url_join(url, sizeof(url), "udp", NULL, q->hostname, port, NULL);
    *status = ffurl_open_whitelist(&FEC_CONTEXT->peer[row], url, q->flags, &q->h->interrupt_callback,
                                   &q->options, q->h->protocol_whitelist, q->h->protocol_blacklist, q->h);
    return true;
}
bool ff_vive_prompeg_close(uint64_t ref, uint64_t row)
{
    ffurl_closep(&FEC_CONTEXT->peer[row]);
    return true;
}
bool ff_vive_prompeg_options(uint64_t ref)
{
    av_dict_free(&FEC_JOB->options);
    return true;
}
bool ff_vive_prompeg_release(uint64_t ref)
{
    av_freep(&FEC_CONTEXT->state);
    return true;
}
bool ff_vive_prompeg_finish(uint64_t ref)
{
    FEC_JOB->h->max_packet_size = FEC_CONTEXT->peer[0]->max_packet_size;
    return true;
}
bool ff_vive_prompeg_report(uint64_t ref, uint64_t which)
{
    ViveFEC *q = FEC_JOB;
    switch (which) {
    case 0: av_log(q->h, AV_LOG_ERROR, "L * D must be <= 100\n"); break;
    case 1: av_log(q->h, AV_LOG_ERROR, "Invalid RTP base port %d\n", q->base_port); break;
    case 2: av_log(q->h, AV_LOG_INFO, "ProMPEG CoP#3-R2 FEC L=%d D=%d\n", FEC_CONTEXT->l, FEC_CONTEXT->d); break;
    case 3: av_log(q->h, AV_LOG_ERROR, "Invalid RTP packet size\n"); break;
    case 4: av_log(q->h, AV_LOG_ERROR, "Failed to allocate the FEC buffer\n"); break;
    case 5: av_log(q->h, AV_LOG_ERROR, "Unsupported stream format (expected MPEG-TS over RTP)\n"); break;
    case 6: av_log(q->h, AV_LOG_ERROR, "The RTP packet size must be constant (set pkt_size)\n"); break;
    }
    return true;
}
bool ff_vive_prompeg_allocate(uint64_t ref, uint64_t bytes, uint64_t size, uint64_t *present)
{
    PrompegContext *s = FEC_CONTEXT;
    s->state = av_mallocz(bytes);
    s->state_size = bytes;
    s->packet_size = size;
    *present = s->state != NULL;
    return true;
}
bool ff_vive_prompeg_entropy(uint64_t *seed)
{
    *seed = av_get_random_seed();
    return true;
}
bool ff_vive_prompeg_submit(uint64_t ref, uint64_t initialize, uint64_t seed, uint64_t *status)
{
    ViveFEC *q = FEC_JOB;
    PrompegContext *s = FEC_CONTEXT;
    return vive_prompeg_packet(ref, q->src, FFMAX(q->size, 0), s->state, s->state_size, s->packet_size,
                               s->l, s->d, initialize, seed, AVERROR(EINVAL), status);
}
bool ff_vive_prompeg_dispatch(uint64_t ref, uint64_t row, const uint8_t *packet, size_t size, uint64_t *status)
{
    *status = ffurl_write(FEC_CONTEXT->peer[row], packet, size);
    return true;
}

static int prompeg_open(URLContext *h, const char *uri, int flags)
{
    PrompegContext *s = h->priv_data;
    char host[256];
    ViveFEC q = { .h = h, .hostname = host, .flags = flags };
    uint64_t status;
    av_url_split(NULL, 0, NULL, 0, host, sizeof(host), &q.base_port, NULL, 0, uri);
    return vive_url_prompeg_open((uintptr_t)&q, q.base_port, s->ttl, s->l, s->d, AVERROR(EINVAL),
                                 AVERROR(EIO), &status) ? (int)status : AVERROR_BUG;
}
static int prompeg_close(URLContext *h)
{
    ViveFEC q = { .h = h };
    return vive_url_prompeg_close((uintptr_t)&q) ? 0 : AVERROR_BUG;
}
static int prompeg_write(URLContext *h, const uint8_t *buf, int size)
{
    PrompegContext *s = h->priv_data;
    ViveFEC q = { .h = h, .src = buf, .size = size };
    uint64_t status;
    return vive_url_prompeg_write((uintptr_t)&q, size, s->state != NULL, s->l, h->flags & AVFMT_FLAG_BITEXACT,
                                  AVERROR_INVALIDDATA, AVERROR(ENOMEM), &status) ? (int)status : AVERROR_BUG;
}
