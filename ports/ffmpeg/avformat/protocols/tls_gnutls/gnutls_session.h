/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct GnuCall {
    GnuMaterial material;
    URLContext *h;
    const char *uri;
    AVDictionary **options;
    uint8_t *read;
    const uint8_t *write;
} GnuCall;

static GnuCall *gnu_call(uint64_t ref) { return (GnuCall *)(uintptr_t)ref; }
static TLSContext *gnu_context(uint64_t ref) { return gnu_call(ref)->h->priv_data; }
static URLContext *gnu_transport(TLSContext *c) { return c->tls_shared.is_dtls ? c->tls_shared.udp : c->tls_shared.tcp; }

bool ff_vive_gnu_global_init(uint64_t ref) { ff_gnutls_init(); return true; }

bool ff_vive_gnu_socket_open(uint64_t ref, uint64_t *rc)
{
    GnuCall *job = gnu_call(ref);
    *rc = ff_tls_open_underlying(&gnu_context(ref)->tls_shared, job->h, job->uri, job->options);
    return true;
}

bool ff_vive_gnu_options(uint64_t ref, uint64_t *external, uint64_t *datagram, uint64_t *listen,
                         uint64_t *numeric, uint64_t *verify, uint64_t *ca, uint64_t *files,
                         uint64_t *buffers, uint64_t *srtp, uint64_t *mtu)
{
    TLSShared *s = &gnu_context(ref)->tls_shared;
    *external = s->external_sock; *datagram = s->is_dtls; *listen = s->listen;
    *numeric = s->numerichost; *verify = s->verify; *ca = s->ca_file != NULL;
    *files = (s->cert_file != NULL) + 2u * (s->key_file != NULL);
    *buffers = (s->cert_buf != NULL) + 2u * (s->key_buf != NULL);
    *srtp = s->use_srtp; *mtu = s->mtu;
    return true;
}

bool ff_vive_gnu_start(uint64_t ref, uint64_t listen, uint64_t datagram, uint64_t *rc)
{
    *rc = gnutls_init(&gnu_context(ref)->session, (listen ? GNUTLS_SERVER : GNUTLS_CLIENT) |
                                                 (datagram ? GNUTLS_DATAGRAM : 0));
    return true;
}

bool ff_vive_gnu_sni_name(uint64_t ref, uint64_t *present)
{
    *present = gnu_context(ref)->tls_shared.host != NULL;
    return true;
}

bool ff_vive_gnu_sni(uint64_t ref)
{
    TLSContext *c = gnu_context(ref);
    gnutls_server_name_set(c->session, GNUTLS_NAME_DNS, c->tls_shared.host, strlen(c->tls_shared.host));
    return true;
}

bool ff_vive_gnu_credentials_alloc(uint64_t ref, uint64_t *rc)
{
    *rc = gnutls_certificate_allocate_credentials(&gnu_context(ref)->cred);
    return true;
}

bool ff_vive_gnu_trust_store(uint64_t ref, uint64_t file, uint64_t *rc)
{
    TLSContext *c = gnu_context(ref);
    *rc = 0;
    if (file) *rc = gnutls_certificate_set_x509_trust_file(c->cred, c->tls_shared.ca_file, GNUTLS_X509_FMT_PEM);
#if GNUTLS_VERSION_NUMBER >= 0x030020
    else *rc = gnutls_certificate_set_x509_system_trust(c->cred);
#endif
    return true;
}

bool ff_vive_gnu_verify_flags(uint64_t ref, uint64_t verify)
{
    gnutls_certificate_set_verify_flags(gnu_context(ref)->cred, verify ? GNUTLS_VERIFY_ALLOW_X509_V1_CA_CRT : 0);
    return true;
}

bool ff_vive_gnu_identity(uint64_t ref, uint64_t kind, uint64_t *rc)
{
    TLSContext *c = gnu_context(ref);
    TLSShared *s = &c->tls_shared;
    GnuMaterial *m = &gnu_call(ref)->material;
    if (kind == 0)
        *rc = gnutls_certificate_set_x509_key_file(c->cred, s->cert_file, s->key_file, GNUTLS_X509_FMT_PEM);
    else if (kind == 1) {
        gnutls_datum_t cert = { (unsigned char *)s->cert_buf, strlen(s->cert_buf) };
        gnutls_datum_t key = { (unsigned char *)s->key_buf, strlen(s->key_buf) };
        *rc = gnutls_certificate_set_x509_key_mem(c->cred, &cert, &key, GNUTLS_X509_FMT_PEM);
    } else {
        *rc = gnutls_certificate_set_x509_key(c->cred, &m->cert, 1, m->key);
    }
    return true;
}

bool ff_vive_gnu_release(uint64_t ref)
{
    TLSContext *c = gnu_context(ref);
    TLSShared *s = &c->tls_shared;
    if (c->need_shutdown) gnutls_bye(c->session, GNUTLS_SHUT_WR);
    if (c->session) gnutls_deinit(c->session);
    if (c->cred) gnutls_certificate_free_credentials(c->cred);
    if (!s->external_sock) ffurl_closep(s->is_dtls ? &s->udp : &s->tcp);
    ff_gnutls_deinit();
    return true;
}

bool ff_vive_gnu_class(uint64_t code, uint64_t *kind)
{
    switch ((int)code) {
    case GNUTLS_E_AGAIN: *kind = 0; break;
    case GNUTLS_E_INTERRUPTED:
#ifdef GNUTLS_E_PREMATURE_TERMINATION
    case GNUTLS_E_PREMATURE_TERMINATION:
#endif
        *kind = 1; break;
    case GNUTLS_E_WARNING_ALERT_RECEIVED: *kind = 2; break;
    default: *kind = 3; break;
    }
    return true;
}

bool ff_vive_gnu_transport_error(uint64_t ref, uint64_t *rc)
{
    TLSContext *c = gnu_context(ref);
    *rc = c->io_err;
    c->io_err = 0;
    return true;
}

bool ff_vive_gnu_notice(uint64_t ref, uint64_t event, uint64_t status)
{
    URLContext *h = gnu_call(ref)->h;
    TLSContext *c = h->priv_data;
    TLSShared *s = &c->tls_shared;
    const char *error = gnutls_strerror((int)status);
    switch (event) {
    case 0: case 14: av_log(h, AV_LOG_ERROR, "%s\n", error); break;
    case 1: av_log(h, AV_LOG_ERROR, "Unable to set cert/key files %s and %s: %s\n", s->cert_file,s->key_file,error); break;
    case 2: av_log(h, AV_LOG_ERROR, "cert and key required\n"); break;
    case 3: av_log(h, AV_LOG_ERROR, "Unable to set cert/key memory: %s\n", error); break;
    case 4: av_log(h, AV_LOG_VERBOSE, "No server certificate provided, using self-signed\n"); break;
    case 5: av_log(h, AV_LOG_ERROR, "Unable to set self-signed certificate: %s\n", error); break;
    case 6: av_log(c, AV_LOG_ERROR, "Unable to set SRTP profile: %s\n", error); break;
    case 7: av_log(h, AV_LOG_ERROR, "Unable to verify peer certificate: %s\n", error); break;
    case 8: av_log(h, AV_LOG_ERROR, "Peer certificate failed verification\n"); break;
    case 9: av_log(h, AV_LOG_ERROR, "Unsupported certificate type\n"); break;
    case 10: av_log(h, AV_LOG_ERROR, "The certificate's owner does not match hostname %s\n", s->host); break;
    case 12: av_log(h, AV_LOG_ERROR, "IO error: %s\n", av_err2str((int)status)); break;
    case 13: av_log(h, AV_LOG_WARNING, "%s\n", error); break;
    }
    return true;
}

static ssize_t gnu_transport_result(TLSContext *c, int actual)
{
    uint64_t rc, err, remember;
    if (!vive_url_gnutls_callback(actual, AVERROR_EXIT, AVERROR(EAGAIN), &rc, &err, &remember))
        return AVERROR_BUG;
    if (remember) c->io_err = actual;
    if (err) errno = err == 1 ? EAGAIN : EIO;
    return (ssize_t)rc;
}

static ssize_t gnu_pull(gnutls_transport_ptr_t ctx, void *buf, size_t size)
{
    TLSContext *c = ctx;
    int got = ffurl_read(gnu_transport(c), buf, size);
    if (got >= 0 && c->tls_shared.is_dtls && c->tls_shared.listen && !c->dest_addr_len) {
        ff_udp_get_last_recv_addr(c->tls_shared.udp,&c->dest_addr,&c->dest_addr_len);
        int rc = ff_udp_set_remote_addr(c->tls_shared.udp,(struct sockaddr *)&c->dest_addr,c->dest_addr_len,1);
        if (rc < 0) { av_log(c, AV_LOG_ERROR, "Failed connecting udp context\n"); return rc; }
        av_log(c, AV_LOG_TRACE, "Set UDP remote addr on UDP socket, now 'connected'\n");
    }
    return gnu_transport_result(c, got);
}

static ssize_t gnu_push(gnutls_transport_ptr_t ctx, const void *buf, size_t size)
{
    TLSContext *c = ctx;
    return gnu_transport_result(c, ffurl_write(gnu_transport(c), buf, size));
}

static int gnu_timeout(gnutls_transport_ptr_t ctx, unsigned ms)
{
    TLSContext *c = ctx;
    int fd = ffurl_get_file_handle(c->tls_shared.udp);
    if (fd < 0) return 0;
    struct pollfd descriptor = { .fd = fd, .events = POLLIN };
    int rc = poll(&descriptor, 1, ms);
    return rc > 0 ? 1 : rc;
}

bool ff_vive_gnu_transport(uint64_t ref, uint64_t datagram, uint64_t mtu)
{
    TLSContext *c = gnu_context(ref);
    gnutls_credentials_set(c->session, GNUTLS_CRD_CERTIFICATE, c->cred);
    gnutls_transport_set_pull_function(c->session, gnu_pull);
    gnutls_transport_set_push_function(c->session, gnu_push);
    gnutls_transport_set_ptr(c->session, c);
    if (datagram) {
        gnutls_transport_set_pull_timeout_function(c->session, gnu_timeout);
        if (mtu) gnutls_dtls_set_mtu(c->session, mtu);
    }
    gnutls_set_default_priority(c->session);
    return true;
}

bool ff_vive_gnu_srtp_profile(uint64_t ref, uint64_t *rc)
{
    *rc = gnutls_srtp_set_profile(gnu_context(ref)->session, GNUTLS_SRTP_AES128_CM_HMAC_SHA1_80);
    return true;
}

bool ff_vive_gnu_blocking(uint64_t ref, uint64_t handshake)
{
    GnuCall *job = gnu_call(ref);
    URLContext *io = gnu_transport(gnu_context(ref));
    io->flags = (io->flags & ~AVIO_FLAG_NONBLOCK) | (handshake ? 0 : job->h->flags & AVIO_FLAG_NONBLOCK);
    return true;
}

bool ff_vive_gnu_interrupt(uint64_t ref, uint64_t *stop)
{
    *stop = ff_check_interrupt(&gnu_call(ref)->h->interrupt_callback);
    return true;
}

bool ff_vive_gnu_handshake(uint64_t ref, uint64_t *rc, uint64_t *fatal)
{
    int status = gnutls_handshake(gnu_context(ref)->session);
    *rc = status;
    *fatal = gnutls_error_is_fatal(status);
    return true;
}

bool ff_vive_gnu_shutdown_ready(uint64_t ref) { gnu_context(ref)->need_shutdown = 1; return true; }

bool ff_vive_gnu_verify(uint64_t ref, uint64_t *rc, uint64_t *invalid)
{
    unsigned flags = 0;
    *rc = gnutls_certificate_verify_peers2(gnu_context(ref)->session, &flags);
    *invalid = flags & GNUTLS_CERT_INVALID;
    return true;
}

bool ff_vive_gnu_x509(uint64_t ref, uint64_t *supported)
{
    *supported = gnutls_certificate_type_get(gnu_context(ref)->session) == GNUTLS_CRT_X509;
    return true;
}

bool ff_vive_gnu_check_name(uint64_t ref, uint64_t *valid)
{
    TLSContext *c = gnu_context(ref);
    unsigned size = 0;
    gnutls_x509_crt_t cert = NULL;
    const gnutls_datum_t *chain = gnutls_certificate_get_peers(c->session, &size);
    *valid = 0;
    if (c->tls_shared.host && chain && size && gnutls_x509_crt_init(&cert) >= 0) {
        if (gnutls_x509_crt_import(cert, chain, GNUTLS_X509_FMT_DER) >= 0)
            *valid = gnutls_x509_crt_check_hostname(cert, c->tls_shared.host);
        gnutls_x509_crt_deinit(cert);
    }
    return true;
}

bool ff_vive_gnu_mtu(uint64_t ref, uint64_t *size)
{
    *size = gnutls_dtls_get_data_mtu(gnu_context(ref)->session);
    return true;
}

bool ff_vive_gnu_record(uint64_t ref, uint64_t writing, uint64_t size, uint64_t *rc)
{
    GnuCall *job = gnu_call(ref);
    TLSContext *c = gnu_context(ref);
    *rc = writing ? gnutls_record_send(c->session, job->write, size)
                  : gnutls_record_recv(c->session, job->read, size);
    return true;
}

static int tls_handshake(URLContext *h)
{
    GnuCall job = { .h = h };
    uint64_t rc;
    return vive_url_gnutls_handshake((uintptr_t)&job, &rc) ? (int)rc : AVERROR_BUG;
}

static int tls_open(URLContext *h, const char *uri, int flags, AVDictionary **options)
{
    GnuCall job = { .h = h, .uri = uri, .options = options };
    uint64_t rc;
    bool ok = vive_url_gnutls_open((uintptr_t)&job, &rc);
    ff_vive_gnu_material_release((uintptr_t)&job);
    return ok ? (int)rc : AVERROR_BUG;
}

static int dtls_open(URLContext *h, const char *uri, int flags, AVDictionary **options)
{
    ((TLSContext *)h->priv_data)->tls_shared.is_dtls = 1;
    return tls_open(h, uri, flags, options);
}

static int tls_read(URLContext *h, uint8_t *buf, int size)
{
    GnuCall job = { .h = h, .read = buf };
    uint64_t rc;
    return vive_url_gnutls_io((uintptr_t)&job, 0, size, gnu_context((uintptr_t)&job)->tls_shared.is_dtls, &rc)
           ? (int)rc : AVERROR_BUG;
}

static int tls_write(URLContext *h, const uint8_t *buf, int size)
{
    GnuCall job = { .h = h, .write = buf };
    uint64_t rc;
    return vive_url_gnutls_io((uintptr_t)&job, 1, size, gnu_context((uintptr_t)&job)->tls_shared.is_dtls, &rc)
           ? (int)rc : AVERROR_BUG;
}

static int tls_close(URLContext *h)
{
    GnuCall job = { .h = h };
    ff_vive_gnu_release((uintptr_t)&job);
    return 0;
}
