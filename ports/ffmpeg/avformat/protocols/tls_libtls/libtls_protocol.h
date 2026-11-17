/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_libtls.h>

typedef struct LibTLSURL {
    URLContext *h;
    TLSContext *c;
    const char *uri;
    AVDictionary **options;
    struct tls_config *cfg;
    const uint8_t *src;
    uint8_t *dst;
    int size;
} LibTLSURL;

static ssize_t tls_read_callback(struct tls *ctx, void *buf, size_t size, void *arg)
{
    int raw = ffurl_read(arg, buf, size);
    uint64_t ret;
    return vive_url_libtls_callback(raw, AVERROR(EAGAIN), AVERROR_EXIT, TLS_WANT_POLLIN, &ret) ? (ssize_t)ret : -1;
}

static ssize_t tls_write_callback(struct tls *ctx, const void *buf, size_t size, void *arg)
{
    int raw = ffurl_write(arg, buf, size);
    uint64_t ret;
    return vive_url_libtls_callback(raw, AVERROR(EAGAIN), AVERROR_EXIT, TLS_WANT_POLLOUT, &ret) ? (ssize_t)ret : -1;
}

bool ff_vive_libtls_init(uint64_t ref) { return tls_init() != -1; }

bool ff_vive_libtls_child_open(uint64_t ref, uint64_t *status)
{
    LibTLSURL *op = (LibTLSURL *)(uintptr_t)ref;
    *status = ff_tls_open_underlying(&op->c->tls_shared, op->h, op->uri, op->options);
    return true;
}

bool ff_vive_libtls_options(uint64_t ref, uint64_t *server, uint64_t *ca, uint64_t *cert,
                            uint64_t *key, uint64_t *verify)
{
    TLSShared *s = &((LibTLSURL *)(uintptr_t)ref)->c->tls_shared;
    *server = s->listen; *ca = s->ca_file != NULL; *cert = s->cert_file != NULL;
    *key = s->key_file != NULL; *verify = s->verify;
    return true;
}

bool ff_vive_libtls_session_new(uint64_t ref, uint64_t server)
{
    TLSContext *c = ((LibTLSURL *)(uintptr_t)ref)->c;
    c->ctx = server ? tls_server() : tls_client();
    return c->ctx != NULL;
}

bool ff_vive_libtls_config_new(uint64_t ref)
{
    LibTLSURL *op = (LibTLSURL *)(uintptr_t)ref;
    op->cfg = tls_config_new();
    return op->cfg != NULL;
}

bool ff_vive_libtls_config_set(uint64_t ref, uint64_t field)
{
    LibTLSURL *op = (LibTLSURL *)(uintptr_t)ref;
    TLSShared *s = &op->c->tls_shared;
    switch (field) {
    case 0: return tls_config_set_protocols(op->cfg, TLS_PROTOCOLS_ALL) != -1;
    case 1: return tls_config_set_ciphers(op->cfg, "compat") != -1;
    case 2: return tls_config_set_ca_file(op->cfg, s->ca_file) != -1;
    case 3: return tls_config_set_cert_file(op->cfg, s->cert_file) != -1;
    default: return tls_config_set_key_file(op->cfg, s->key_file) != -1;
    }
}

bool ff_vive_libtls_no_verify(uint64_t ref)
{
    struct tls_config *cfg = ((LibTLSURL *)(uintptr_t)ref)->cfg;
    tls_config_insecure_noverifycert(cfg);
    tls_config_insecure_noverifyname(cfg);
    tls_config_insecure_noverifytime(cfg);
    return true;
}

bool ff_vive_libtls_configure(uint64_t ref)
{
    LibTLSURL *op = (LibTLSURL *)(uintptr_t)ref;
    return tls_configure(op->c->ctx, op->cfg) != -1;
}

bool ff_vive_libtls_establish(uint64_t ref, uint64_t server)
{
    TLSContext *c = ((LibTLSURL *)(uintptr_t)ref)->c;
    TLSShared *s = &c->tls_shared;
    if (!server) return tls_connect_cbs(c->ctx, tls_read_callback, tls_write_callback, s->tcp, s->host) != -1;
    struct tls *connection;
    int ret = tls_accept_cbs(c->ctx, &connection, tls_read_callback, tls_write_callback, s->tcp);
    if (!ret) {
        tls_free(c->ctx);
        c->ctx = connection;
    }
    return ret != -1;
}

bool ff_vive_libtls_config_release(uint64_t ref)
{
    LibTLSURL *op = (LibTLSURL *)(uintptr_t)ref;
    if (op->cfg) tls_config_free(op->cfg);
    op->cfg = NULL;
    return true;
}

bool ff_vive_libtls_release(uint64_t ref, uint64_t session)
{
    TLSContext *c = ((LibTLSURL *)(uintptr_t)ref)->c;
    if (session) {
        tls_close(c->ctx);
        tls_free(c->ctx);
        c->ctx = NULL;
    } else {
        ffurl_closep(&c->tls_shared.tcp);
    }
    return true;
}

bool ff_vive_libtls_has_session(uint64_t ref, uint64_t *present)
{
    *present = ((LibTLSURL *)(uintptr_t)ref)->c->ctx != NULL;
    return true;
}

bool ff_vive_libtls_log(uint64_t ref, uint64_t config)
{
    LibTLSURL *op = (LibTLSURL *)(uintptr_t)ref;
    av_log(op->h, AV_LOG_ERROR, "%s\n", config ? tls_config_error(op->cfg) : tls_error(op->c->ctx));
    return true;
}

bool ff_vive_libtls_io(uint64_t ref, uint64_t write, uint64_t *code)
{
    LibTLSURL *op = (LibTLSURL *)(uintptr_t)ref;
    *code = write ? tls_write(op->c->ctx, op->src, op->size) : tls_read(op->c->ctx, op->dst, op->size);
    return true;
}

static int ff_tls_close(URLContext *h)
{
    LibTLSURL op = { .h=h, .c=h->priv_data };
    return vive_url_libtls_close((uintptr_t)&op) ? 0 : AVERROR_BUG;
}

static int ff_tls_open(URLContext *h, const char *uri, int flags, AVDictionary **opts)
{
    LibTLSURL op = { .h=h, .c=h->priv_data, .uri=uri, .options=opts };
    uint64_t status;
    return vive_url_libtls_open((uintptr_t)&op, AVERROR(EIO), &status) ? (int)status : AVERROR_BUG;
}

static int libtls_io(LibTLSURL *op, bool write)
{
    uint64_t status;
    return vive_url_libtls_io((uintptr_t)op, write, TLS_WANT_POLLIN, TLS_WANT_POLLOUT,
                              AVERROR(EAGAIN), AVERROR_EOF, AVERROR(EIO), &status) ? (int)status : AVERROR_BUG;
}

static int ff_tls_read(URLContext *h, uint8_t *dst, int size)
{
    LibTLSURL op = { .h=h, .c=h->priv_data, .dst=dst, .size=size };
    return libtls_io(&op, false);
}

static int ff_tls_write(URLContext *h, const uint8_t *src, int size)
{
    LibTLSURL op = { .h=h, .c=h->priv_data, .src=src, .size=size };
    return libtls_io(&op, true);
}
