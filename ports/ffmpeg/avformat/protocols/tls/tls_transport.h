/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_tls.h>

typedef struct TLSRoute {
    TLSShared *s;
    URLContext *parent;
    AVDictionary **options;
    const char *uri, *proxy;
    char *environment_proxy;
    char transport[200];
    int port;
} TLSRoute;

bool ff_vive_tls_query(uint64_t ref, uint64_t at, uint64_t *status)
{
    TLSRoute *r = (TLSRoute *)(uintptr_t)ref;
    *status = ff_parse_opts_from_query_string(r->s, r->uri + at, 1);
    return true;
}

bool ff_vive_tls_fields(uint64_t ref, uint64_t *port, uint64_t *datagram, uint64_t *listen,
                        uint64_t *mtu, uint64_t *host_given)
{
    TLSRoute *r = (TLSRoute *)(uintptr_t)ref;
    TLSShared *s = r->s;
    av_url_split(NULL, 0, NULL, 0, s->underlying_host, sizeof(s->underlying_host), &r->port, NULL, 0, r->uri);
    *port = r->port; *datagram = s->is_dtls; *listen = s->listen; *mtu = s->mtu; *host_given = s->host != NULL;
    return true;
}

bool ff_vive_tls_query_listen(uint64_t ref, uint64_t at, uint64_t *found)
{
    TLSRoute *r = (TLSRoute *)(uintptr_t)ref;
    char value[50];
    *found = !!av_find_info_tag(value, sizeof(value), "listen", r->uri + at);
    return true;
}

bool ff_vive_tls_set_listen(uint64_t ref)
{
    ((TLSRoute *)(uintptr_t)ref)->s->listen = 1;
    return true;
}

bool ff_vive_tls_numeric_host(uint64_t ref)
{
    TLSShared *s = ((TLSRoute *)(uintptr_t)ref)->s;
    struct addrinfo hints = { .ai_flags = AI_NUMERICHOST }, *ai = NULL;
    if (!getaddrinfo(s->underlying_host, NULL, &hints, &ai)) {
        s->numerichost = 1;
        freeaddrinfo(ai);
    }
    return true;
}

bool ff_vive_tls_default_host(uint64_t ref)
{
    TLSShared *s = ((TLSRoute *)(uintptr_t)ref)->s;
    s->host = av_strdup(s->underlying_host);
    return s->host != NULL;
}

bool ff_vive_tls_proxy_settings(uint64_t ref, uint64_t *bypass, uint64_t *http)
{
    TLSRoute *r = (TLSRoute *)(uintptr_t)ref;
    char *no_proxy = getenv_utf8("no_proxy");
    r->environment_proxy = getenv_utf8("http_proxy");
    r->proxy = r->s->http_proxy ? r->s->http_proxy : r->environment_proxy;
    *bypass = ff_http_match_no_proxy(no_proxy, r->s->underlying_host);
    freeenv_utf8(no_proxy);
    if (!r->proxy) { *http = 0; return true; }
    return vive_url_tls_http_proxy((const uint8_t *)r->proxy, strlen(r->proxy), http);
}

bool ff_vive_tls_direct(uint64_t ref, uint64_t datagram, uint64_t wildcard, uint64_t at, uint64_t synthetic)
{
    TLSRoute *r = (TLSRoute *)(uintptr_t)ref;
    ff_url_join(r->transport, sizeof(r->transport), datagram ? "udp" : "tcp", NULL,
                wildcard ? "" : r->s->underlying_host, r->port, "%s", synthetic ? "?listen=1" : r->uri + at);
    return true;
}

bool ff_vive_tls_proxy(uint64_t ref)
{
    TLSRoute *r = (TLSRoute *)(uintptr_t)ref;
    char host[200], auth[200], dest[200];
    int port;
    av_url_split(NULL, 0, auth, sizeof(auth), host, sizeof(host), &port, NULL, 0, r->proxy);
    ff_url_join(dest, sizeof(dest), NULL, NULL, r->s->underlying_host, r->port, NULL);
    ff_url_join(r->transport, sizeof(r->transport), "httpproxy", auth, host, port, "/%s", dest);
    return true;
}

bool ff_vive_tls_number(uint64_t ref, uint64_t field, uint64_t value)
{
    static const char *const names[] = { "localport", "connect", "fifo_size", "pkt_size" };
    av_dict_set_int(((TLSRoute *)(uintptr_t)ref)->options, names[field], (int64_t)value, 0);
    return true;
}

bool ff_vive_tls_local_address(uint64_t ref)
{
    TLSRoute *r = (TLSRoute *)(uintptr_t)ref;
    av_dict_set(r->options, "localaddr", r->s->underlying_host, 0);
    return true;
}

bool ff_vive_tls_open_child(uint64_t ref, uint64_t datagram, uint64_t *status)
{
    TLSRoute *r = (TLSRoute *)(uintptr_t)ref;
    URLContext *h = r->parent;
    *status = ffurl_open_whitelist(datagram ? &r->s->udp : &r->s->tcp, r->transport, AVIO_FLAG_READ_WRITE,
                                   &h->interrupt_callback, r->options, h->protocol_whitelist, h->protocol_blacklist, h);
    return true;
}

int ff_tls_open_underlying(TLSShared *s, URLContext *parent, const char *uri, AVDictionary **options)
{
    TLSRoute route = { .s = s, .parent = parent, .options = options, .uri = uri };
    uint64_t status;
    bool ok = vive_url_tls_underlying((uintptr_t)&route, (const uint8_t *)uri, strlen(uri), AVERROR(ENOMEM), &status);
    freeenv_utf8(route.environment_proxy);
    return ok ? (int)status : AVERROR_BUG;
}

typedef struct TLSInput {
    const char *url;
    AVBPrint *output;
    URLContext *input;
    AVDictionary *options;
    uint8_t scratch[MAX_URL_SIZE];
} TLSInput;

bool ff_vive_tls_input_open(uint64_t ref, uint64_t *status)
{
    TLSInput *in = (TLSInput *)(uintptr_t)ref;
    *status = ffurl_open_whitelist(&in->input, in->url, AVIO_FLAG_READ, NULL, &in->options, NULL, NULL, NULL);
    return true;
}

bool ff_vive_tls_input_read(uint64_t ref, uint8_t *data, size_t size, uint64_t *got)
{
    *got = ffurl_read(((TLSInput *)(uintptr_t)ref)->input, data, (int)size);
    return true;
}

bool ff_vive_tls_append(uint64_t ref, const uint8_t *data, size_t size)
{
    AVBPrint *out = ((TLSInput *)(uintptr_t)ref)->output;
    av_bprint_append_data(out, (const char *)data, (unsigned)size);
    return av_bprint_is_complete(out);
}

bool ff_vive_tls_input_notice(uint64_t ref, uint64_t event, uint64_t size)
{
    TLSInput *in = (TLSInput *)(uintptr_t)ref;
    if (!event) av_log(NULL, AV_LOG_ERROR, "TLS: Failed to open url %s\n", in->url);
    else if (event == 1) av_log(NULL, AV_LOG_ERROR, "TLS: Failed to read from url=%s, key is %s\n", in->url, in->output->str);
    else av_log(NULL, AV_LOG_ERROR, "TLS: Exceed max size %.*s, %s\n", (int)size, in->scratch, in->output->str);
    return true;
}

bool ff_vive_tls_input_close(uint64_t ref)
{
    TLSInput *in = (TLSInput *)(uintptr_t)ref;
    ffurl_closep(&in->input);
    av_dict_free(&in->options);
    return true;
}

int ff_url_read_all(const char *url, AVBPrint *bp)
{
    TLSInput input = { .url = url, .output = bp };
    uint64_t status;
    return vive_url_tls_read_all((uintptr_t)&input, input.scratch, sizeof(input.scratch), AVERROR_EOF,
                                 AVERROR(EIO), &status) ? (int)status : AVERROR_BUG;
}
