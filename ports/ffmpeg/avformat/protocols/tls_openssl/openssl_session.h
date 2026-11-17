/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <openssl_events.h>
bool ff_vive_ossl_options(uint64_t ref, uint64_t *listen, uint64_t *verify, uint64_t *named,
                          uint64_t *srtp, uint64_t *external, uint64_t *mtu)
{
    TLSShared *s = &((OpenSSLURL *)(uintptr_t)ref)->c->tls_shared;
    *listen = s->listen; *verify = s->verify; *named = !s->numerichost;
    *srtp = s->use_srtp; *external = s->external_sock; *mtu = s->mtu;
    return true;
}

bool ff_vive_ossl_datagram(uint64_t ref)
{
    ((OpenSSLURL *)(uintptr_t)ref)->c->tls_shared.is_dtls = 1;
    return true;
}

bool ff_vive_ossl_transport(uint64_t ref, uint64_t *result)
{
    OpenSSLURL *op = (OpenSSLURL *)(uintptr_t)ref;
    *result = ff_tls_open_underlying(&op->c->tls_shared, op->h, op->uri, op->options);
    return true;
}

bool ff_vive_ossl_context(uint64_t ref, uint64_t datagram, uint64_t listen)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    const SSL_METHOD *method = datagram ? (listen ? DTLS_server_method() : DTLS_client_method())
                                        : (listen ? TLS_server_method() : TLS_client_method());
    c->ctx = SSL_CTX_new(method);
    return c->ctx != NULL;
}

bool ff_vive_ossl_min_version(uint64_t ref)
{
    return SSL_CTX_set_min_proto_version(((OpenSSLURL *)(uintptr_t)ref)->c->ctx, TLS1_VERSION) != 0;
}

bool ff_vive_ossl_sources(uint64_t ref, uint64_t *ca, uint64_t *cert_file, uint64_t *key_file,
                          uint64_t *cert_data, uint64_t *key_data)
{
    TLSShared *s = &((OpenSSLURL *)(uintptr_t)ref)->c->tls_shared;
    *ca = s->ca_file != NULL; *cert_file = s->cert_file != NULL; *key_file = s->key_file != NULL;
    *cert_data = s->cert_buf != NULL; *key_data = s->key_buf != NULL;
    return true;
}

bool ff_vive_ossl_ca(uint64_t ref, uint64_t named)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    return named ? SSL_CTX_load_verify_locations(c->ctx, c->tls_shared.ca_file, NULL)
                 : SSL_CTX_set_default_verify_paths(c->ctx);
}

bool ff_vive_ossl_pem_open(uint64_t ref, uint64_t key)
{
    OpenSSLURL *op = (OpenSSLURL *)(uintptr_t)ref;
    TLSShared *s = &op->c->tls_shared;
    op->pem = BIO_new_mem_buf(key ? s->key_buf : s->cert_buf, -1);
    return op->pem != NULL;
}

bool ff_vive_ossl_pem_parse(uint64_t ref, uint64_t key)
{
    OpenSSLURL *op = (OpenSSLURL *)(uintptr_t)ref;
    if (key) return (op->key = PEM_read_bio_PrivateKey(op->pem, NULL, NULL, NULL)) != NULL;
    return (op->cert = PEM_read_bio_X509(op->pem, NULL, NULL, NULL)) != NULL;
}

bool ff_vive_ossl_pem_close(uint64_t ref)
{
    OpenSSLURL *op = (OpenSSLURL *)(uintptr_t)ref;
    BIO_free(op->pem);
    op->pem = NULL;
    return true;
}

bool ff_vive_ossl_credential(uint64_t ref, uint64_t key, uint64_t source)
{
    OpenSSLURL *op = (OpenSSLURL *)(uintptr_t)ref;
    TLSContext *c = op->c;
    TLSShared *s = &c->tls_shared;
    if (key) {
        if (source == 0) return SSL_CTX_use_PrivateKey_file(c->ctx, s->key_file, SSL_FILETYPE_PEM) > 0;
        return SSL_CTX_use_PrivateKey(c->ctx, op->key) == 1;
    }
    if (source == 0) return SSL_CTX_use_certificate_chain_file(c->ctx, s->cert_file) > 0;
    return SSL_CTX_use_certificate(c->ctx, op->cert) == 1;
}

bool ff_vive_ossl_generate(uint64_t ref, uint64_t cert, uint64_t *status)
{
    OpenSSLURL *op = (OpenSSLURL *)(uintptr_t)ref;
    *status = cert ? openssl_gen_certificate(op->key, &op->cert, NULL) : openssl_gen_private_key(&op->key);
    return true;
}

bool ff_vive_ossl_verify(uint64_t ref)
{
    SSL_CTX_set_verify(((OpenSSLURL *)(uintptr_t)ref)->c->ctx, SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, NULL);
    return true;
}

bool ff_vive_ossl_srtp(uint64_t ref)
{
    return SSL_CTX_set_tlsext_use_srtp(((OpenSSLURL *)(uintptr_t)ref)->c->ctx, "SRTP_AES128_CM_SHA1_80") == 0;
}

bool ff_vive_ossl_session(uint64_t ref)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    c->ssl = SSL_new(c->ctx);
    return c->ssl != NULL;
}

bool ff_vive_ossl_server_name(uint64_t ref, uint64_t mode)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    if (mode != 0) return SSL_set_tlsext_host_name(c->ssl, c->tls_shared.host) != 0;
    SSL_set_hostflags(c->ssl, X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);
    return SSL_set1_host(c->ssl, c->tls_shared.host) != 0;
}

bool ff_vive_ossl_attach_log(uint64_t ref)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    SSL_set_ex_data(c->ssl, 0, c);
    SSL_CTX_set_info_callback(c->ctx, openssl_info_callback);
    return true;
}

bool ff_vive_ossl_attach_bio(uint64_t ref)
{
    init_bio_method(((OpenSSLURL *)(uintptr_t)ref)->h);
    return true;
}

bool ff_vive_ossl_set_mtu(uint64_t ref, uint64_t size)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    c->tls_shared.mtu = (int)size;
    SSL_set_options(c->ssl, SSL_OP_NO_QUERY_MTU);
    SSL_set_mtu(c->ssl, size);
    DTLS_set_link_mtu(c->ssl, size);
    return true;
}

bool ff_vive_ossl_role(uint64_t ref, uint64_t listen)
{
    TLSContext *c = ((OpenSSLURL *)(uintptr_t)ref)->c;
    if (listen) SSL_set_accept_state(c->ssl); else SSL_set_connect_state(c->ssl);
    return true;
}

bool ff_vive_ossl_negotiate(uint64_t ref, uint64_t listen, uint64_t *status)
{
    SSL *ssl = ((OpenSSLURL *)(uintptr_t)ref)->c->ssl;
    *status = listen ? SSL_accept(ssl) : SSL_connect(ssl);
    return true;
}

bool ff_vive_ossl_notice(uint64_t ref, uint64_t kind, uint64_t value)
{
    OpenSSLURL *op = (OpenSSLURL *)(uintptr_t)ref;
    TLSContext *c = op->c;
    URLContext *h = op->h;
    switch (kind) {
    case 0: av_log(h, AV_LOG_WARNING, "Failure setting default verify locations: %s\n", openssl_get_error(c)); break;
    case 1: av_log(h, AV_LOG_ERROR, "SSL_CTX_load_verify_locations %s\n", openssl_get_error(c)); break;
    case 2: av_log(h, AV_LOG_ERROR, "Unable to load cert file %s: %s\n", c->tls_shared.cert_file, openssl_get_error(c)); break;
    case 3: av_log(c, AV_LOG_ERROR, "SSL: Init SSL_CTX_use_certificate failed, %s\n", openssl_get_error(c)); break;
    case 4: av_log(h, AV_LOG_ERROR, "Unable to load key file %s: %s\n", c->tls_shared.key_file, openssl_get_error(c)); break;
    case 5: av_log(c, AV_LOG_ERROR, "Init SSL_CTX_use_PrivateKey failed, %s\n", openssl_get_error(c)); break;
    case 6: av_log(h, AV_LOG_VERBOSE, "No server certificate provided, using self-signed\n"); break;
    case 7: av_log(c, AV_LOG_ERROR, "SSL_CTX_use_certificate failed for self-signed cert, %s\n", openssl_get_error(c)); break;
    case 8: av_log(c, AV_LOG_ERROR, "SSL_CTX_use_PrivateKey failed for self-signed cert, %s\n", openssl_get_error(c)); break;
    case 9: av_log(c, AV_LOG_ERROR, "Failed to connect %s\n", op->uri); break;
    case 10: av_log(c, AV_LOG_ERROR, "Failed to drive SSL context, ret=%d\n", (int)value); break;
    case 11: av_log(c, AV_LOG_VERBOSE, "Setup ok, MTU=%d\n", (int)value); break;
    case 12: av_log(h, AV_LOG_ERROR, "Unable to negotiate TLS/SSL session\n"); break;
    case 13: av_log(h, AV_LOG_ERROR, "%s\n", openssl_get_error(c)); break;
    case 14: av_log(h, AV_LOG_ERROR, "Failed to set minimum TLS version to TLSv1\n"); break;
    case 15: av_log(c, AV_LOG_ERROR, "Init SSL_CTX_set_tlsext_use_srtp failed, profiles=SRTP_AES128_CM_SHA1_80, %s\n", openssl_get_error(c)); break;
    case 16: av_log(h, AV_LOG_ERROR, "Failed to set hostname for TLS/SSL verification: %s\n", openssl_get_error(c)); break;
    case 18: av_log(NULL, AV_LOG_ERROR, "BIO_new_mem_buf failed\n"); break;
    case 19: av_log(NULL, AV_LOG_ERROR, "Failed to parse certificate from string\n"); break;
    case 20: av_log(NULL, AV_LOG_ERROR, "Failed to parse private key from string\n"); break;
    case 17: av_log(h, AV_LOG_ERROR, "Failed to set hostname for SNI: %s\n", openssl_get_error(c)); break;
    }
    return true;
}

static int dtls_handshake(URLContext *h)
{
    OpenSSLURL op = { .h=h, .c=h->priv_data };
    uint64_t status;
    return vive_url_ossl_handshake((uintptr_t)&op, !!(h->flags & AVIO_FLAG_NONBLOCK),
                                   AVERROR(EAGAIN), AVERROR(EIO), &status) ? (int)status : AVERROR_BUG;
}

static int ossl_open(URLContext *h, const char *uri, AVDictionary **opts, bool datagram)
{
    OpenSSLURL op = { .h=h, .c=h->priv_data, .uri=uri, .options=opts };
    uint64_t status;
    bool ok = vive_url_ossl_open((uintptr_t)&op, datagram, !!(h->flags & AVIO_FLAG_NONBLOCK), AVERROR(EAGAIN),
                                 AVERROR(EIO), AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR_EXTERNAL, &status);
    X509_free(op.cert);
    EVP_PKEY_free(op.key);
    return ok ? (int)status : AVERROR_BUG;
}

static int dtls_start(URLContext *h, const char *uri, int flags, AVDictionary **opts)
{
    return ossl_open(h, uri, opts, true);
}

static int tls_open(URLContext *h, const char *uri, int flags, AVDictionary **opts)
{
    return ossl_open(h, uri, opts, false);
}

static int ossl_io(OpenSSLURL *op, int write, int size)
{
    uint64_t ret;
    return vive_url_ossl_io((uintptr_t)op, write, size, op->c->tls_shared.is_dtls, !!(op->h->flags & AVIO_FLAG_NONBLOCK),
                            AVERROR_EOF, AVERROR(EAGAIN), AVERROR(EIO), &ret) ? (int)ret : AVERROR_BUG;
}

static int tls_read(URLContext *h, uint8_t *buf, int size)
{
    OpenSSLURL op = { .h=h, .c=h->priv_data, .dst=buf };
    return ossl_io(&op, 0, size);
}

static int tls_write(URLContext *h, const uint8_t *buf, int size)
{
    OpenSSLURL op = { .h=h, .c=h->priv_data, .src=buf };
    return ossl_io(&op, 1, size);
}


static int tls_get_file_handle(URLContext *h) { return ffurl_get_file_handle(ossl_transport(h->priv_data)); }
static int tls_get_short_seek(URLContext *h) { return ffurl_get_short_seek(ossl_transport(h->priv_data)); }
