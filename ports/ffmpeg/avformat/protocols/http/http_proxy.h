/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

typedef struct HttpProxy {
    URLContext *h;
    HTTPContext *s;
    const char *path, *host, *auth, *lower_url;
} HttpProxy;

bool ff_vive_http_proxy_streamed(uint64_t ref, uint64_t streamed)
{
    ((HttpProxy *)(uintptr_t)ref)->h->is_streamed = streamed;
    return true;
}

bool ff_vive_http_proxy_connect(uint64_t ref, uint64_t *status)
{
    HttpProxy *p = (HttpProxy *)(uintptr_t)ref;
    URLContext *h = p->h;
    *status = ffurl_open_whitelist(&p->s->hd, p->lower_url, AVIO_FLAG_READ_WRITE, &h->interrupt_callback,
                                   NULL, h->protocol_whitelist, h->protocol_blacklist, h);
    return true;
}

bool ff_vive_http_proxy_send(uint64_t ref, uint64_t start, uint64_t *status)
{
    HttpProxy *p = (HttpProxy *)(uintptr_t)ref;
    const char *path = p->path + start;
    char *auth = ff_http_auth_create_response(&p->s->proxy_auth_state, p->auth, path, "CONNECT");
    uint64_t count;
    bool ok = vive_url_http_proxy_format((const uint8_t *)path, strlen(path), (const uint8_t *)p->host, strlen(p->host),
                                         (const uint8_t *)auth, auth ? strlen(auth) : 0, auth != NULL,
                                         p->s->buffer, sizeof(p->s->buffer), &count);
    av_free(auth);
    if (!ok) return false;
    *status = ffurl_write(p->s->hd, p->s->buffer, count);
    return true;
}

bool ff_vive_http_proxy_begin(uint64_t ref, uint64_t *previous)
{
    HTTPContext *s = ((HttpProxy *)(uintptr_t)ref)->s;
    s->buf_ptr = s->buf_end = s->buffer;
    s->line_count = 0;
    s->filesize = UINT64_MAX;
    *previous = s->proxy_auth_state.auth_type;
    return true;
}

bool ff_vive_http_proxy_headers(uint64_t ref, uint64_t *status)
{
    *status = http_read_header(((HttpProxy *)(uintptr_t)ref)->h);
    return true;
}

bool ff_vive_http_proxy_auth(uint64_t ref, uint64_t *code, uint64_t *type, uint64_t *stale)
{
    HTTPContext *s = ((HttpProxy *)(uintptr_t)ref)->s;
    *code = s->http_code; *type = s->proxy_auth_state.auth_type; *stale = s->proxy_auth_state.stale;
    return true;
}

bool ff_vive_http_proxy_close(uint64_t ref)
{
    ffurl_closep(&((HttpProxy *)(uintptr_t)ref)->s->hd);
    return true;
}

static int http_proxy_open(URLContext *h, const char *uri, int flags)
{
    char hostname[1024], host[1024], auth[1024], path[1024], lower[100];
    int port;
    uint64_t status;
    HttpProxy p = { h, h->priv_data, path, host, auth, lower };
    av_url_split(NULL, 0, auth, sizeof(auth), hostname, sizeof(hostname), &port, path, sizeof(path), uri);
    ff_url_join(host, sizeof(host), NULL, NULL, hostname, port, NULL);
    ff_url_join(lower, sizeof(lower), "tcp", NULL, hostname, port, NULL);
    return vive_url_http_proxy_open((uintptr_t)&p, (const uint8_t *)path, strlen(path), p.s->seekable,
                                    AVERROR(EIO), &status) ? (int)status : AVERROR_BUG;
}
