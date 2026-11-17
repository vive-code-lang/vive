/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtp.h>

typedef struct ViveSecureURL {
    URLContext *h;
    const char *uri;
    int flags, size;
    AVDictionary **options;
    uint8_t *dst;
    const uint8_t *src;
} ViveSecureURL;
#define SECURE_JOB ((ViveSecureURL *)(uintptr_t)ref)
#define SECURE_CONTEXT ((SRTPProtoContext *)SECURE_JOB->h->priv_data)

bool ff_vive_secure_configure(uint64_t ref, uint64_t writing, uint64_t *status)
{
    SRTPProtoContext *s = SECURE_CONTEXT;
    *status = writing ? ff_srtp_set_crypto(&s->srtp_out, s->out_suite, s->out_params)
                      : ff_srtp_set_crypto(&s->srtp_in, s->in_suite, s->in_params);
    return true;
}
bool ff_vive_secure_open(uint64_t ref, uint64_t *status, uint64_t *maximum)
{
    ViveSecureURL *q = SECURE_JOB;
    SRTPProtoContext *s = SECURE_CONTEXT;
    char hostname[256], path[1024], url[1024];
    int port;
    av_url_split(NULL, 0, NULL, 0, hostname, sizeof(hostname), &port, path, sizeof(path), q->uri);
    ff_url_join(url, sizeof(url), "rtp", NULL, hostname, port, "%s", path);
    *status = ffurl_open_whitelist(&s->rtp_hd, url, q->flags, &q->h->interrupt_callback,
                                    q->options, q->h->protocol_whitelist, q->h->protocol_blacklist, q->h);
    *maximum = s->rtp_hd ? s->rtp_hd->max_packet_size : 0;
    return true;
}
bool ff_vive_secure_finish(uint64_t ref, uint64_t maximum)
{
    SECURE_JOB->h->max_packet_size = maximum;
    SECURE_JOB->h->is_streamed = 1;
    return true;
}
bool ff_vive_secure_release(uint64_t ref, uint64_t writing)
{
    SRTPProtoContext *s = SECURE_CONTEXT;
    ff_srtp_free(writing ? &s->srtp_out : &s->srtp_in);
    return true;
}
bool ff_vive_secure_close(uint64_t ref)
{
    ffurl_closep(&SECURE_CONTEXT->rtp_hd);
    return true;
}
bool ff_vive_secure_read(uint64_t ref, uint64_t *size)
{
    *size = ffurl_read(SECURE_CONTEXT->rtp_hd, SECURE_JOB->dst, SECURE_JOB->size);
    return true;
}
bool ff_vive_secure_recover(uint64_t ref, uint64_t size, uint64_t *status, uint64_t *decoded)
{
    int length = size;
    *status = ff_srtp_decrypt(&SECURE_CONTEXT->srtp_in, SECURE_JOB->dst, &length);
    *decoded = length;
    return true;
}
bool ff_vive_secure_protect(uint64_t ref, uint64_t size, uint64_t *status)
{
    SRTPProtoContext *s = SECURE_CONTEXT;
    *status = ff_srtp_encrypt(&s->srtp_out, SECURE_JOB->src, size, s->encryptbuf, sizeof(s->encryptbuf));
    return true;
}
bool ff_vive_secure_write(uint64_t ref, uint64_t cipher, uint64_t size, uint64_t *status)
{
    SRTPProtoContext *s = SECURE_CONTEXT;
    *status = ffurl_write(s->rtp_hd, cipher ? s->encryptbuf : SECURE_JOB->src, size);
    return true;
}
static int srtp_close(URLContext *h)
{
    ViveSecureURL q = { .h = h };
    return vive_url_srtp_close((uintptr_t)&q) ? 0 : AVERROR_BUG;
}
static int srtp_open(URLContext *h, const char *uri, int flags, AVDictionary **options)
{
    SRTPProtoContext *s = h->priv_data;
    ViveSecureURL q = { .h = h, .uri = uri, .flags = flags, .options = options };
    uint64_t status;
    return vive_url_srtp_open((uintptr_t)&q, s->out_suite && s->out_params, s->in_suite && s->in_params,
                              sizeof(s->encryptbuf), &status) ? (int)status : AVERROR_BUG;
}
static int srtp_read(URLContext *h, uint8_t *buf, int size)
{
    SRTPProtoContext *s = h->priv_data;
    ViveSecureURL q = { .h = h, .dst = buf, .size = size };
    uint64_t status;
    return vive_url_srtp_read((uintptr_t)&q, s->srtp_in.aes != NULL, &status) ? (int)status : AVERROR_BUG;
}
static int srtp_write(URLContext *h, const uint8_t *buf, int size)
{
    SRTPProtoContext *s = h->priv_data;
    ViveSecureURL q = { .h = h, .src = buf };
    uint64_t status;
    return vive_url_srtp_write((uintptr_t)&q, s->srtp_out.aes != NULL, size, &status) ? (int)status : AVERROR_BUG;
}
