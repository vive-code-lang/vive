/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_openssl.h>

typedef struct OpenSSLURL {
    URLContext *h;
    TLSContext *c;
    const char *uri;
    AVDictionary **options;
    BIO *bio, *pem;
    uint8_t *dst;
    const uint8_t *src;
    EVP_PKEY *key;
    X509 *cert;
    int ssl_error;
} OpenSSLURL;

static URLContext **ossl_transport_slot(TLSContext *c)
{
    return c->tls_shared.is_dtls ? &c->tls_shared.udp : &c->tls_shared.tcp;
}

static URLContext *ossl_transport(TLSContext *c) { return *ossl_transport_slot(c); }

int ff_tls_set_external_socket(URLContext *h, URLContext *socket)
{
    *ossl_transport_slot(h->priv_data) = socket;
    return 0;
}

bool ff_vive_ossl_material_export(uint64_t ref, const uint8_t *label, size_t nlabel, uint8_t *dest, size_t size)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    return SSL_export_keying_material(c->ssl, dest, size, (const char *)label, nlabel, NULL, 0, 0) != 0;
}

bool ff_vive_ossl_export_notice(uint64_t ref)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    av_log(c, AV_LOG_ERROR, "Failed to export SRTP material, %s\n", openssl_get_error(c));
    return true;
}

int ff_dtls_export_materials(URLContext *h, char *out, size_t size)
{
    OpenSSLURL op = { .h=h, .c=h->priv_data };
    uint64_t status;
    return vive_url_ossl_export((uintptr_t)&op, (uint8_t *)out, size, &status) ? (int)status : AVERROR_BUG;
}

bool ff_vive_ossl_status(uint64_t ref, uint64_t result, uint64_t *retry, uint64_t *ended)
{
    OpenSSLURL *op = (OpenSSLURL *)(uintptr_t)ref;
    int code = op->ssl_error = SSL_get_error(op->c->ssl, (int)result);
    *retry = code == SSL_ERROR_WANT_READ || code == SSL_ERROR_WANT_WRITE;
    *ended = code == SSL_ERROR_ZERO_RETURN;
    return true;
}

bool ff_vive_ossl_next_error(uint64_t ref, uint64_t *code)
{
    *code = ERR_get_error();
    return true;
}

bool ff_vive_ossl_report_error(uint64_t ref, uint64_t kind, uint64_t code)
{
    OpenSSLURL *op = (OpenSSLURL *)(uintptr_t)ref;
    switch (kind) {
    case 0: av_log(op->h, AV_LOG_ERROR, "%s\n", ERR_error_string((unsigned long)code, NULL)); break;
    case 1: av_log(op->h, AV_LOG_ERROR, "IO error: %s\n", av_err2str((int)code)); break;
    case 2: av_log(op->h, AV_LOG_ERROR, "Unknown error\n"); break;
    case 3: av_log(op->c, AV_LOG_ERROR, "Handshake failed, r0=%d, r1=%d\n", (int)code, op->ssl_error); break;
    case 4: av_log(op->c, AV_LOG_TRACE, "Handshake success, r0=%d\n", (int)code); break;
    }
    return true;
}

bool ff_vive_ossl_take_io_error(uint64_t ref, uint64_t *code)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    *code = c->io_err;
    c->io_err = 0;
    return true;
}

bool ff_vive_ossl_record_io_error(uint64_t ref, uint64_t code)
{
    ((OpenSSLURL *)(uintptr_t)ref)->c->io_err = (int)code;
    return true;
}

bool ff_vive_ossl_retry_flag(uint64_t ref, uint64_t flag)
{
    BIO *bio = ((OpenSSLURL *)(uintptr_t)ref)->bio;
    if (!flag) BIO_clear_retry_flags(bio);
    else if (flag == 1) BIO_set_retry_read(bio);
    else BIO_set_retry_write(bio);
    return true;
}

bool ff_vive_ossl_socket_io(uint64_t ref, uint64_t write, uint64_t size, uint64_t *result)
{
    OpenSSLURL *op = (OpenSSLURL *)(uintptr_t)ref;
    URLContext *child = ossl_transport(op->c);
    *result = write ? ffurl_write(child, op->src, (int)size) : ffurl_read(child, op->dst, (int)size);
    return true;
}

bool ff_vive_ossl_use_peer(uint64_t ref, uint64_t *result)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    URLContext *udp = c->tls_shared.udp;
    ff_udp_get_last_recv_addr(udp, &c->dest_addr, &c->dest_addr_len);
    int ret = ff_udp_set_remote_addr(udp, (struct sockaddr *)&c->dest_addr, c->dest_addr_len, 1);
    if (ret < 0) av_log(c, AV_LOG_ERROR, "Failed connecting udp context\n");
    else av_log(c, AV_LOG_TRACE, "Set UDP remote addr on UDP socket, now 'connected'\n");
    *result = ret;
    return true;
}

bool ff_vive_ossl_nonblock(uint64_t ref, uint64_t value)
{
    URLContext *child = ossl_transport(((OpenSSLURL *)(uintptr_t)ref)->c);
    child->flags = (child->flags & ~AVIO_FLAG_NONBLOCK) | (value ? AVIO_FLAG_NONBLOCK : 0);
    return true;
}

bool ff_vive_ossl_secure_io(uint64_t ref, uint64_t write, uint64_t size, uint64_t *result)
{
    OpenSSLURL *op = (OpenSSLURL *)(uintptr_t)ref;
    *result = write ? SSL_write(op->c->ssl, op->src, (int)size) : SSL_read(op->c->ssl, op->dst, (int)size);
    return true;
}

bool ff_vive_ossl_data_mtu(uint64_t ref, uint64_t *size)
{
    *size = DTLS_get_data_mtu(((OpenSSLURL *)(uintptr_t)ref)->c->ssl);
    return true;
}

bool ff_vive_ossl_handshake_step(uint64_t ref, uint64_t *result)
{
    *result = SSL_do_handshake(((OpenSSLURL *)(uintptr_t)ref)->c->ssl);
    return true;
}

bool ff_vive_ossl_handshake_done(uint64_t ref, uint64_t *finished)
{
    *finished = SSL_is_init_finished(((OpenSSLURL *)(uintptr_t)ref)->c->ssl) == TLS_ST_OK;
    return true;
}

bool ff_vive_ossl_release_mask(uint64_t ref, uint64_t *session, uint64_t *ctx, uint64_t *owned, uint64_t *method)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    *session = c->ssl != NULL;
    *ctx = c->ctx != NULL;
    *owned = !c->tls_shared.external_sock;
    *method = c->url_bio_method != NULL;
    return true;
}

bool ff_vive_ossl_release_part(uint64_t ref, uint64_t part)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    switch (part) {
    case 0: SSL_shutdown(c->ssl); SSL_free(c->ssl); c->ssl = NULL; break;
    case 1: SSL_CTX_free(c->ctx); c->ctx = NULL; break;
    case 2: ffurl_closep(ossl_transport_slot(c)); break;
    case 3: BIO_meth_free(c->url_bio_method); c->url_bio_method = NULL; break;
    }
    return true;
}

static int tls_close(URLContext *h)
{
    OpenSSLURL op = { .h=h, .c=h->priv_data };
    return vive_url_ossl_close((uintptr_t)&op) ? 0 : AVERROR_BUG;
}
