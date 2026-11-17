/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/mem.h"
#include <vive_rtmpe.h>

typedef struct ViveRTMPE {
    URLContext *h;
    const char *host;
    uint8_t *data;
    const uint8_t *source;
    int size;
} ViveRTMPE;
#define CRYPT_JOB ((ViveRTMPE *)(uintptr_t)ref)
#define CRYPT_CTX ((RTMPEContext *)CRYPT_JOB->h->priv_data)

bool ff_vive_rtmpe_new_dh(uint64_t ref, uint64_t bits, uint64_t *found)
{
    RTMPEContext *s = CRYPT_CTX;
    ff_dh_free(s->dh);
    s->dh = ff_dh_init(bits);
    *found = s->dh != NULL;
    return true;
}
bool ff_vive_rtmpe_generate(uint64_t ref, uint64_t *status)
{
    *status = ff_dh_generate_public_key(CRYPT_CTX->dh);
    return true;
}
bool ff_vive_rtmpe_write_key(uint64_t ref, uint8_t *dst, size_t n, uint64_t *status)
{
    *status = ff_dh_write_public_key(CRYPT_CTX->dh, dst, n);
    return true;
}
bool ff_vive_rtmpe_shared(uint64_t ref, const uint8_t *pub, size_t n, uint8_t *dst, size_t cap, uint64_t *status)
{
    *status = ff_dh_compute_shared_secret_key(CRYPT_CTX->dh, pub, n, dst, cap);
    return true;
}
bool ff_vive_rtmpe_rc4_key(uint64_t ref, uint64_t output, const uint8_t *key, size_t size)
{
    RTMPEContext *s = CRYPT_CTX;
    av_rc4_init(output ? &s->key_out : &s->key_in, key, size * 8, 1);
    return true;
}
bool ff_vive_rtmpe_xtea(const uint8_t *key, size_t key_size, uint8_t *sig, size_t size)
{
    struct AVXTEA ctx;
    av_xtea_le_init(&ctx, key);
    av_xtea_le_crypt(&ctx, sig, sig, 1, NULL, 0);
    return true;
}
bool ff_vive_rtmpe_blowfish(const uint8_t *key, size_t size, uint64_t lo, uint64_t hi, uint64_t *a, uint64_t *b)
{
    struct AVBlowfish ctx;
    uint32_t x = lo, y = hi;
    av_blowfish_init(&ctx, key, size);
    av_blowfish_crypt_ecb(&ctx, &x, &y, 0);
    *a = x;
    *b = y;
    return true;
}
bool ff_vive_rtmpe_open(uint64_t ref, uint64_t tunnel, uint64_t port, uint64_t *status)
{
    ViveRTMPE *q = CRYPT_JOB;
    char url[1024];
    ff_url_join(url, sizeof(url), tunnel ? "ffrtmphttp" : "tcp", NULL, q->host, port, NULL);
    *status = ffurl_open_whitelist(&CRYPT_CTX->stream, url, AVIO_FLAG_READ_WRITE, &q->h->interrupt_callback,
                                   NULL, q->h->protocol_whitelist, q->h->protocol_blacklist, q->h);
    return true;
}
bool ff_vive_rtmpe_close(uint64_t ref)
{
    av_freep(&CRYPT_CTX->ciphertext);
    CRYPT_CTX->ciphertext_capacity = 0;
    ffurl_closep(&CRYPT_CTX->stream);
    return true;
}
bool ff_vive_rtmpe_release(uint64_t ref)
{
    ff_dh_free(CRYPT_CTX->dh);
    CRYPT_CTX->dh = NULL;
    return true;
}
bool ff_vive_rtmpe_nonblock(uint64_t ref, uint64_t enabled)
{
    if (enabled) CRYPT_CTX->stream->flags |= AVIO_FLAG_NONBLOCK;
    else CRYPT_CTX->stream->flags &= ~AVIO_FLAG_NONBLOCK;
    return true;
}
bool ff_vive_rtmpe_read(uint64_t ref, uint64_t *status)
{
    *status = ffurl_read(CRYPT_CTX->stream, CRYPT_JOB->data, CRYPT_JOB->size);
    return true;
}
bool ff_vive_rtmpe_write(uint64_t ref, uint64_t *status)
{
    *status = ffurl_write(CRYPT_CTX->stream, CRYPT_JOB->source, CRYPT_JOB->size);
    return true;
}
bool ff_vive_rtmpe_reserve(uint64_t ref, uint64_t *status)
{
    RTMPEContext *s = CRYPT_CTX;
    av_fast_malloc(&s->ciphertext, &s->ciphertext_capacity, CRYPT_JOB->size);
    CRYPT_JOB->data = s->ciphertext;
    *status = s->ciphertext ? 0 : AVERROR(ENOMEM);
    return true;
}
bool ff_vive_rtmpe_rc4(uint64_t ref, uint64_t output, uint64_t size)
{
    RTMPEContext *s = CRYPT_CTX;
    av_rc4_crypt(output ? &s->key_out : &s->key_in, CRYPT_JOB->data, CRYPT_JOB->source, size, NULL, 1);
    CRYPT_JOB->source = CRYPT_JOB->data;
    return true;
}
bool ff_vive_rtmpe_skip(uint64_t ref, uint64_t output, uint64_t size)
{
    RTMPEContext *s = CRYPT_CTX;
    uint8_t scratch[RTMP_HANDSHAKE_PACKET_SIZE];
    av_rc4_crypt(output ? &s->key_out : &s->key_in, scratch, NULL, size, NULL, 1);
    return true;
}
bool ff_vive_rtmpe_ready(uint64_t ref)
{
    CRYPT_CTX->handshaked = 1;
    return true;
}

int ff_rtmpe_gen_pub_key(URLContext *h, uint8_t *buf)
{
    ViveRTMPE q = { .h = h };
    uint64_t status;
    return vive_rtmpe_generate((uintptr_t)&q, buf, RTMP_HANDSHAKE_PACKET_SIZE, AVERROR(ENOMEM),
                               &status) ? (int)status : AVERROR_BUG;
}
int ff_rtmpe_compute_secret_key(URLContext *h, const uint8_t *server, const uint8_t *client, int type)
{
    ViveRTMPE q = { .h = h };
    uint8_t shared[128], digest[32];
    uint64_t status;
    return vive_rtmpe_session_keys((uintptr_t)&q, server, RTMP_HANDSHAKE_PACKET_SIZE, client, RTMP_HANDSHAKE_PACKET_SIZE,
                                   shared, sizeof(shared), digest, sizeof(digest), type, AVERROR(ENOMEM),
                                   &status) ? (int)status : AVERROR_BUG;
}
void ff_rtmpe_encrypt_sig(URLContext *h, uint8_t *sig, const uint8_t *digest, int type)
{
    uint8_t key[24];
    vive_rtmpe_signature(sig, 32, digest, 32, key, sizeof(key), type);
}
int ff_rtmpe_update_keystream(URLContext *h)
{
    ViveRTMPE q = { .h = h };
    return vive_rtmpe_advance((uintptr_t)&q) ? 0 : AVERROR_BUG;
}
static int rtmpe_close(URLContext *h)
{
    ViveRTMPE q = { .h = h };
    return vive_url_rtmpe_close((uintptr_t)&q) ? 0 : AVERROR_BUG;
}
static int rtmpe_open(URLContext *h, const char *uri, int flags)
{
    RTMPEContext *s = h->priv_data;
    char host[256];
    int port;
    ViveRTMPE q = { .h = h, .host = host };
    uint64_t status;
    av_url_split(NULL, 0, NULL, 0, host, sizeof(host), &port, NULL, 0, uri);
    return vive_url_rtmpe_open((uintptr_t)&q, s->tunneling, port, &status) ? (int)status : AVERROR_BUG;
}
static int rtmpe_read(URLContext *h, uint8_t *data, int size)
{
    RTMPEContext *s = h->priv_data;
    ViveRTMPE q = { .h = h, .data = data, .source = data, .size = size };
    uint64_t status;
    return vive_url_rtmpe_read((uintptr_t)&q, s->handshaked, h->flags & AVIO_FLAG_NONBLOCK,
                               &status) ? (int)status : AVERROR_BUG;
}
static int rtmpe_write(URLContext *h, const uint8_t *data, int size)
{
    RTMPEContext *s = h->priv_data;
    ViveRTMPE q = { .h = h, .source = data, .size = size };
    uint64_t status;
    return vive_url_rtmpe_write((uintptr_t)&q, s->handshaked, size, &status) ? (int)status : AVERROR_BUG;
}
