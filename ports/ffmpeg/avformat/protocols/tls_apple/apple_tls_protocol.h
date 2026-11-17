/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_apple_tls.h>

typedef struct AppleTLSCall {
    URLContext *h;
    const char *uri;
    AVDictionary **options;
    void *read_data;
    const void *write_data;
    SecTrustRef peer;
#if HAVE_SECITEMIMPORT
    AVIOContext *pem;
    uint8_t *buf;
    CFStringRef path;
    CFDataRef data;
    CFArrayRef certs, keys;
    SecIdentityRef identity;
#endif
} AppleTLSCall;

static AppleTLSCall *apple_call(uint64_t ref) { return (AppleTLSCall *)(uintptr_t)ref; }
static TLSContext *apple_context(uint64_t ref) { return apple_call(ref)->h->priv_data; }

bool ff_vive_apple_open_socket(uint64_t ref, uint64_t *result)
{
    AppleTLSCall *call = apple_call(ref);
    *result = ff_tls_open_underlying(&apple_context(ref)->tls_shared, call->h, call->uri, call->options);
    return true;
}

bool ff_vive_apple_options(uint64_t ref, uint64_t *listening, uint64_t *verify, uint64_t *ca, uint64_t *cert)
{
    TLSShared *s = &apple_context(ref)->tls_shared;
    *listening = s->listen;
    *verify = s->verify;
    *ca = s->ca_file != NULL;
    *cert = s->cert_file != NULL;
    return true;
}

bool ff_vive_apple_context(uint64_t ref, uint64_t listening)
{
    TLSContext *c = apple_context(ref);
    c->ssl_context = SSLCreateContext(NULL, listening ? kSSLServerSide : kSSLClientSide, kSSLStreamType);
    return c->ssl_context != NULL;
}

bool ff_vive_apple_statuses(uint64_t ref, uint64_t *waiting, uint64_t *auth,
                            uint64_t *graceful, uint64_t *silent, uint64_t *chain, uint64_t *bad_cert)
{
    *waiting = errSSLWouldBlock;
    *auth = errSSLServerAuthCompleted;
    *graceful = errSSLClosedGraceful;
    *silent = errSSLClosedNoNotify;
    *chain = errSSLXCertChainInvalid;
    *bad_cert = errSSLBadCert;
    return true;
}

bool ff_vive_apple_error(uint64_t kind, uint64_t *error)
{
    static const int errors[] = { AVERROR(EIO), AVERROR(ENOMEM), AVERROR_UNKNOWN, AVERROR_INVALIDDATA, AVERROR_EOF, AVERROR(EAGAIN) };
    *error = errors[kind];
    return true;
}

bool ff_vive_apple_report(uint64_t ref, uint64_t kind, uint64_t value)
{
    static const char *const text[] = { "Unable to create SSL context\n",
        "Unable to negotiate TLS/SSL session: %i\n", "SSLSetSessionOption: Error %i\n",
        "SSLSetPeerDomainName: Error %i\n", "SSLSetIOFuncs: Error %i\n", "SSLSetConnection: Error %i\n",
        "Invalid certificate chain\n", "IO Error: %i\n" };
    av_log(apple_call(ref)->h, AV_LOG_ERROR, text[kind], (int)value);
    return true;
}

bool ff_vive_apple_peer(uint64_t ref, uint64_t *result)
{
    *result = SSLCopyPeerTrust(apple_context(ref)->ssl_context, &apple_call(ref)->peer);
    return true;
}

bool ff_vive_apple_anchors(uint64_t ref, uint64_t *result)
{
    *result = SecTrustSetAnchorCertificates(apple_call(ref)->peer, apple_context(ref)->ca_array);
    return true;
}

bool ff_vive_apple_evaluate(uint64_t ref, uint64_t *result, uint64_t *decision)
{
    SecTrustResultType trust = kSecTrustResultInvalid;
    *result = SecTrustEvaluate(apple_call(ref)->peer, &trust);
    *decision = trust;
    return true;
}

bool ff_vive_apple_release_peer(uint64_t ref)
{
    AppleTLSCall *call = apple_call(ref);
    if (call->peer) CFRelease(call->peer);
    call->peer = NULL;
    return true;
}

#if HAVE_SECITEMIMPORT
static const char *apple_pem_path(TLSContext *c, unsigned kind)
{
    const char *const paths[] = { c->tls_shared.ca_file, c->tls_shared.cert_file, c->tls_shared.key_file };
    return paths[kind];
}
#endif

bool ff_vive_apple_pem_begin(uint64_t ref, uint64_t kind, uint64_t *result)
{
#if HAVE_SECITEMIMPORT
    AppleTLSCall *call = apple_call(ref);
    call->path = CFStringCreateWithCString(NULL, apple_pem_path(apple_context(ref), kind), kCFStringEncodingUTF8);
    *result = call->path ? 0 : AVERROR(ENOMEM);
#else
    *result = AVERROR_PATCHWELCOME;
#endif
    return true;
}

bool ff_vive_apple_pem_open(uint64_t ref, uint64_t kind, uint64_t *result)
{
#if HAVE_SECITEMIMPORT
    AppleTLSCall *call = apple_call(ref);
    URLContext *h = call->h;
    *result = ffio_open_whitelist(&call->pem, apple_pem_path(h->priv_data, kind), AVIO_FLAG_READ,
                                  &h->interrupt_callback, NULL, h->protocol_whitelist, h->protocol_blacklist);
#endif
    return true;
}

bool ff_vive_apple_pem_size(uint64_t ref, uint64_t *result)
{
#if HAVE_SECITEMIMPORT
    *result = avio_size(apple_call(ref)->pem);
#endif
    return true;
}

bool ff_vive_apple_pem_alloc(uint64_t ref, uint64_t size)
{
#if HAVE_SECITEMIMPORT
    return (apple_call(ref)->buf = av_malloc(size)) != NULL;
#else
    return false;
#endif
}

bool ff_vive_apple_pem_read(uint64_t ref, uint64_t size, uint64_t *result)
{
#if HAVE_SECITEMIMPORT
    AppleTLSCall *call = apple_call(ref);
    *result = avio_read(call->pem, call->buf, size);
#endif
    return true;
}

bool ff_vive_apple_pem_import(uint64_t ref, uint64_t kind, uint64_t size, uint64_t *result, uint64_t *items)
{
#if HAVE_SECITEMIMPORT
    AppleTLSCall *call = apple_call(ref);
    CFArrayRef *const arrays[] = { &apple_context(ref)->ca_array, &call->certs, &call->keys };
    SecExternalFormat format = kSecFormatPEMSequence;
    SecExternalItemType type = kSecItemTypeAggregate;
    call->data = CFDataCreate(kCFAllocatorDefault, call->buf, size);
    if (!call->data) { *result = AVERROR(ENOMEM); *items = 0; return true; }
    OSStatus status = SecItemImport(call->data, call->path, &format, &type, 0, NULL, NULL, arrays[kind]);
    *result = status == noErr ? 0 : AVERROR_UNKNOWN;
    *items = status == noErr && *arrays[kind] ? CFArrayGetCount(*arrays[kind]) : 0;
#endif
    return true;
}

bool ff_vive_apple_pem_end(uint64_t ref)
{
#if HAVE_SECITEMIMPORT
    AppleTLSCall *call = apple_call(ref);
    av_freep(&call->buf);
    if (call->data) CFRelease(call->data);
    if (call->path) CFRelease(call->path);
    call->data = NULL;
    call->path = NULL;
    avio_closep(&call->pem);
#endif
    return true;
}

bool ff_vive_apple_identity(uint64_t ref)
{
#if HAVE_SECITEMIMPORT
    AppleTLSCall *call = apple_call(ref);
    call->identity = SecIdentityCreate(kCFAllocatorDefault,
                                       (SecCertificateRef)CFArrayGetValueAtIndex(call->certs, 0),
                                       (SecKeyRef)CFArrayGetValueAtIndex(call->keys, 0));
    return call->identity != NULL;
#else
    return false;
#endif
}

bool ff_vive_apple_set_identity(uint64_t ref, uint64_t *result)
{
#if HAVE_SECITEMIMPORT
    AppleTLSCall *call = apple_call(ref);
    CFMutableArrayRef chain = CFArrayCreateMutableCopy(kCFAllocatorDefault, 0, call->certs);
    if (!chain) { *result = AVERROR(ENOMEM); return true; }
    CFArraySetValueAtIndex(chain, 0, call->identity);
    SSLSetCertificate(apple_context(ref)->ssl_context, chain);
    CFRelease(chain);
    *result = 0;
#endif
    return true;
}

bool ff_vive_apple_release_identity(uint64_t ref)
{
#if HAVE_SECITEMIMPORT
    AppleTLSCall *call = apple_call(ref);
    if (call->certs) CFRelease(call->certs);
    if (call->keys) CFRelease(call->keys);
    if (call->identity) CFRelease(call->identity);
    call->certs = NULL;
    call->keys = NULL;
    call->identity = NULL;
#endif
    return true;
}

static OSStatus apple_stream_result(URLContext *h, int writing, size_t *size, int actual)
{
    TLSContext *c = h->priv_data;
    uint64_t count, status, remember;
    if (!vive_url_apple_tls_callback(writing, *size, actual, AVERROR(EAGAIN), AVERROR(ENOENT),
                                     AVERROR(ECONNRESET), errSSLWouldBlock, errSSLClosedGraceful,
                                     errSSLClosedAbort, ioErr, &count, &status, &remember))
        return errSSLInternal;
    *size = count;
    if (remember) c->lastErr = actual;
    return (OSStatus)status;
}

static OSStatus apple_read(SSLConnectionRef connection, void *data, size_t *length)
{
    URLContext *h = (URLContext *)connection;
    TLSContext *c = h->priv_data;
    return apple_stream_result(h, 0, length, ffurl_read(c->tls_shared.tcp, data, *length));
}

static OSStatus apple_write(SSLConnectionRef connection, const void *data, size_t *length)
{
    URLContext *h = (URLContext *)connection;
    TLSContext *c = h->priv_data;
    return apple_stream_result(h, 1, length, ffurl_write(c->tls_shared.tcp, data, *length));
}

bool ff_vive_apple_configure(uint64_t ref, uint64_t which, uint64_t *result)
{
    TLSContext *c = apple_context(ref);
    switch (which) {
    case 0: *result = SSLSetSessionOption(c->ssl_context, kSSLSessionOptionBreakOnServerAuth, true); break;
    case 1: *result = SSLSetPeerDomainName(c->ssl_context, c->tls_shared.host, strlen(c->tls_shared.host)); break;
    case 2: *result = SSLSetIOFuncs(c->ssl_context, apple_read, apple_write); break;
    case 3: *result = SSLSetConnection(c->ssl_context, apple_call(ref)->h); break;
    }
    return true;
}

bool ff_vive_apple_handshake(uint64_t ref, uint64_t *result)
{
    *result = SSLHandshake(apple_context(ref)->ssl_context);
    return true;
}

bool ff_vive_apple_buffered(uint64_t ref, uint64_t *available)
{
    size_t count = 0;
    SSLGetBufferedReadSize(apple_context(ref)->ssl_context, &count);
    *available = count;
    return true;
}

bool ff_vive_apple_crypt(uint64_t ref, uint64_t writing, uint64_t size, uint64_t *status, uint64_t *processed)
{
    AppleTLSCall *call = apple_call(ref);
    SSLContextRef ssl = apple_context(ref)->ssl_context;
    size_t transferred = 0;
    *status = writing ? SSLWrite(ssl, call->write_data, size, &transferred)
                      : SSLRead(ssl, call->read_data, size, &transferred);
    *processed = transferred;
    return true;
}

bool ff_vive_apple_last_error(uint64_t ref, uint64_t *result)
{
    *result = apple_context(ref)->lastErr;
    return true;
}

bool ff_vive_apple_close(uint64_t ref)
{
    TLSContext *c = apple_context(ref);
    if (c->ssl_context) {
        SSLClose(c->ssl_context);
        CFRelease(c->ssl_context);
        c->ssl_context = NULL;
    }
    if (c->ca_array) CFRelease(c->ca_array);
    c->ca_array = NULL;
    ffurl_closep(&c->tls_shared.tcp);
    return true;
}

static int tls_open(URLContext *h, const char *uri, int flags, AVDictionary **options)
{
    AppleTLSCall call = { .h = h, .uri = uri, .options = options };
    uint64_t status;
    return vive_url_apple_tls_open((uintptr_t)&call, &status) ? (int)status : AVERROR_BUG;
}

static int tls_close(URLContext *h)
{
    AppleTLSCall call = { .h = h };
    uint64_t status;
    return vive_url_apple_tls_close((uintptr_t)&call, &status) ? (int)status : AVERROR_BUG;
}

static int tls_read(URLContext *h, uint8_t *buf, int size)
{
    AppleTLSCall call = { .h = h, .read_data = buf };
    uint64_t status;
    return vive_url_apple_tls_io((uintptr_t)&call, 0, size, &status) ? (int)status : AVERROR_BUG;
}

static int tls_write(URLContext *h, const uint8_t *buf, int size)
{
    AppleTLSCall call = { .h = h, .write_data = buf };
    uint64_t status;
    return vive_url_apple_tls_io((uintptr_t)&call, 1, size, &status) ? (int)status : AVERROR_BUG;
}
