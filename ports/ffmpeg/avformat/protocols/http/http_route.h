/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

typedef struct HttpRoute {
    URLContext *h;
    HTTPContext *s;
    AVDictionary **options;
    const char *proxy;
    int port;
    char proto[10], host[1024], display[1024], authority[1024], auth[1024], proxy_auth[1024];
    char path[MAX_URL_SIZE], local[MAX_URL_SIZE + 1], absolute[MAX_URL_SIZE];
} HttpRoute;

bool ff_vive_http_host_name(uint64_t ref)
{
    HttpRoute *r = (HttpRoute *)(uintptr_t)ref;
    ff_url_join(r->authority, sizeof(r->authority), NULL, NULL, r->display, r->port, NULL);
    return true;
}

bool ff_vive_http_net_policy(uint64_t ref, uint64_t kind)
{
    HttpRoute *r = (HttpRoute *)(uintptr_t)ref;
    if (kind == 1) av_log(r->h, AV_LOG_ERROR, "Protocol '%s' not on whitelist '%s'!\n", r->proto, r->h->protocol_whitelist);
    else av_log(r->h, AV_LOG_ERROR, "Protocol '%s' on blacklist '%s'!\n", r->proto, r->h->protocol_blacklist);
    return true;
}

bool ff_vive_http_tls_proxy(uint64_t ref, uint64_t *status)
{
    HttpRoute *r = (HttpRoute *)(uintptr_t)ref;
    *status = av_dict_set(r->options, "http_proxy", r->s->http_proxy, 0);
    return true;
}

bool ff_vive_http_route_proxy(uint64_t ref, uint64_t port, uint64_t *next_port)
{
    HttpRoute *r = (HttpRoute *)(uintptr_t)ref;
    int p;
    ff_url_join(r->absolute, sizeof(r->absolute), r->proto, NULL, r->host, (int)port, "%s", r->path);
    av_url_split(NULL, 0, r->proxy_auth, sizeof(r->proxy_auth), r->host, sizeof(r->host), &p, NULL, 0, r->proxy);
    *next_port = p;
    return true;
}

bool ff_vive_http_lower_open(uint64_t ref, uint64_t tls, uint64_t port, uint64_t *status)
{
    HttpRoute *r = (HttpRoute *)(uintptr_t)ref;
    char lower[1024];
    ff_url_join(lower, sizeof(lower), tls ? "tls" : "tcp", NULL, r->host, (int)port, NULL);
    r->s->nb_connections++;
    *status = ffurl_open_whitelist(&r->s->hd, lower, AVIO_FLAG_READ_WRITE, &r->h->interrupt_callback,
                                   r->options, r->h->protocol_whitelist, r->h->protocol_blacklist, r->h);
    return true;
}

bool ff_vive_http_issue_request(uint64_t ref, uint64_t proxied, uint64_t *status)
{
    HttpRoute *r = (HttpRoute *)(uintptr_t)ref;
    *status = http_connect(r->h, proxied ? r->absolute : r->local, r->local, r->authority, r->auth, r->proxy_auth);
    return true;
}

static int http_open_cnx_internal(URLContext *h, AVDictionary **options)
{
    HttpRoute r = { .h = h, .s = h->priv_data, .options = options };
    char *env_proxy = getenv_utf8("http_proxy"), *env_exclude = getenv_utf8("no_proxy");
    uint64_t status;
    av_url_split(r.proto, sizeof(r.proto), r.auth, sizeof(r.auth), r.host, sizeof(r.host), &r.port,
                 r.path, sizeof(r.path), r.s->location);
    av_strlcpy(r.display, r.host, sizeof(r.display));
    r.proxy = r.s->http_proxy ? r.s->http_proxy : env_proxy;
    bool ok = vive_url_http_route((uintptr_t)&r, (const uint8_t *)r.proto, strlen(r.proto),
                                  (const uint8_t *)r.proxy, r.proxy ? strlen(r.proxy) : 0,
                                  (uint8_t *)r.display, strlen(r.display) + 1, (uint8_t *)r.path, strlen(r.path) + 1,
                                  (uint8_t *)r.local, sizeof(r.local), r.port, ff_http_match_no_proxy(env_exclude, r.host),
                                  h->protocol_whitelist != NULL, av_match_list(r.proto, h->protocol_whitelist, ','),
                                  h->protocol_blacklist != NULL, av_match_list(r.proto, h->protocol_blacklist, ','),
                                  r.s->http_proxy != NULL, r.s->hd != NULL, AVERROR(EINVAL), &status);
    freeenv_utf8(env_exclude);
    freeenv_utf8(env_proxy);
    return ok ? (int)status : AVERROR_BUG;
}
