/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

typedef struct HttpReply { URLContext *h; AVBPrint bytes; } HttpReply;

bool ff_vive_http_reply_text(uint64_t ref, const uint8_t *text, size_t n)
{
    if (n) av_bprint_append_data(&((HttpReply *)(uintptr_t)ref)->bytes, (const char *)text, n);
    return true;
}
bool ff_vive_http_reply_decimal(uint64_t ref, uint64_t value)
{
    av_bprintf(&((HttpReply *)(uintptr_t)ref)->bytes, "%"PRIu64, value);
    return true;
}
bool ff_vive_http_reply_send(uint64_t ref, uint64_t chunked, uint64_t *status)
{
    HttpReply *j = (HttpReply *)(uintptr_t)ref;
    HTTPContext *s = j->h->priv_data;
    s->chunked_post = chunked;
    av_log(j->h, AV_LOG_TRACE, "HTTP reply header: \n%s----\n", j->bytes.str);
    *status = av_bprint_is_complete(&j->bytes) ? ffurl_write(s->hd, (const uint8_t *)j->bytes.str, j->bytes.len) : AVERROR(ENOMEM);
    return true;
}
static int http_write_reply(URLContext *h, int code)
{
    HTTPContext *s = h->priv_data;
    HttpReply j = {.h = h};
    uint64_t status;
    av_bprint_init(&j.bytes, 0, AV_BPRINT_SIZE_UNLIMITED);
    bool ok = vive_url_http_reply((uintptr_t)&j, code, (const uint8_t *)s->content_type, s->content_type ? strlen(s->content_type) : 0,
                                  (const uint8_t *)s->headers, s->headers ? strlen(s->headers) : 0, s->content_type != NULL, AVERROR(EINVAL), &status);
    av_bprint_finalize(&j.bytes, NULL);
    return ok ? (int)status : AVERROR_BUG;
}
bool ff_vive_http_server_transport(uint64_t ref, uint64_t *status)
{
    URLContext *h = (URLContext *)(uintptr_t)ref;
    HTTPContext *s = h->priv_data;
    av_log(h, AV_LOG_TRACE, "Lower protocol\n");
    *status = ffurl_handshake(s->hd);
    return true;
}
bool ff_vive_http_server_headers(uint64_t ref, uint64_t *status)
{
    URLContext *h = (URLContext *)(uintptr_t)ref;
    av_log(h, AV_LOG_TRACE, "Read headers\n");
    *status = http_read_header(h);
    return true;
}
bool ff_vive_http_server_step(uint64_t ref, uint64_t step)
{
    HTTPContext *s = ((URLContext *)(uintptr_t)ref)->priv_data;
    s->handshake_step = step;
    if (step == READ_HEADERS) s->is_connected_server = 1;
    return true;
}
bool ff_vive_http_server_reply(uint64_t ref, uint64_t code, uint64_t *status)
{
    URLContext *h = (URLContext *)(uintptr_t)ref;
    if ((int)code >= 0) av_log(h, AV_LOG_TRACE, "Reply code: %d\n", (int)code);
    *status = http_write_reply(h, (int)code);
    return true;
}
static int http_handshake(URLContext *h)
{
    HTTPContext *s = h->priv_data;
    uint64_t status;
    return vive_url_http_handshake((uintptr_t)h, s->handshake_step, s->reply_code, AVERROR(EINVAL), &status) ? (int)status : AVERROR_BUG;
}

typedef struct HttpListen { URLContext *h; AVDictionary **opts; char host[1024]; int port; } HttpListen;

bool ff_vive_http_listen_option(uint64_t ref, uint64_t *status)
{
    HttpListen *j = (HttpListen *)(uintptr_t)ref;
    HTTPContext *s = j->h->priv_data;
    *status = av_dict_set_int(j->opts, "listen", s->listen, 0);
    return true;
}
bool ff_vive_http_listen_transport(uint64_t ref, uint64_t secure, uint64_t *status)
{
    HttpListen *j = (HttpListen *)(uintptr_t)ref;
    URLContext *h = j->h;
    HTTPContext *s = h->priv_data;
    char url[100];
    ff_url_join(url, sizeof(url), secure ? "tls" : "tcp", NULL, j->host, j->port, NULL);
    *status = ffurl_open_whitelist(&s->hd, url, AVIO_FLAG_READ_WRITE, &h->interrupt_callback, j->opts,
                                   h->protocol_whitelist, h->protocol_blacklist, h);
    return true;
}
bool ff_vive_http_listen_step(uint64_t ref, uint64_t value)
{
    HTTPContext *s = ((HttpListen *)(uintptr_t)ref)->h->priv_data;
    if (value) s->reply_code = 200;
    else s->handshake_step = LOWER_PROTO;
    return true;
}
bool ff_vive_http_listen_handshake(uint64_t ref, uint64_t *status)
{
    *status = http_handshake(((HttpListen *)(uintptr_t)ref)->h);
    return true;
}
bool ff_vive_http_listen_done(uint64_t ref)
{
    HTTPContext *s = ((HttpListen *)(uintptr_t)ref)->h->priv_data;
    av_dict_free(&s->chained_options);
    av_dict_free(&s->cookie_dict);
    return true;
}
static int http_listen(URLContext *h, const char *uri, int flags, AVDictionary **options)
{
    HttpListen j = {.h = h, .opts = options};
    HTTPContext *s = h->priv_data;
    char proto[10];
    uint64_t status;
    av_url_split(proto, sizeof(proto), NULL, 0, j.host, sizeof(j.host), &j.port, NULL, 0, uri);
    return vive_url_http_listen((uintptr_t)&j, (const uint8_t *)proto, strlen(proto), s->listen, &status) ? (int)status : AVERROR_BUG;
}

typedef struct HttpAccept { URLContext *parent, **child, *lower, *accepted; } HttpAccept;
bool ff_vive_http_accept_new(uint64_t ref, uint64_t *status)
{
    HttpAccept *j = (HttpAccept *)(uintptr_t)ref;
    *status = ffurl_alloc(j->child, j->parent->filename, j->parent->flags, &j->lower->interrupt_callback);
    return true;
}
bool ff_vive_http_accept_child(uint64_t ref, uint64_t *status)
{
    HttpAccept *j = (HttpAccept *)(uintptr_t)ref;
    *status = ffurl_accept(j->lower, &j->accepted);
    return true;
}
bool ff_vive_http_accept_done(uint64_t ref, uint64_t accepted)
{
    HttpAccept *j = (HttpAccept *)(uintptr_t)ref;
    if (accepted) {
        HTTPContext *s = (*j->child)->priv_data;
        s->hd = j->accepted;
        s->is_multi_client = 1;
    } else if (j->child) ffurl_closep(j->child);
    return true;
}
static int http_accept(URLContext *h, URLContext **c)
{
    HttpAccept j = {h, c, ((HTTPContext *)h->priv_data)->hd, NULL};
    uint64_t status;
    return vive_url_http_accept((uintptr_t)&j, &status) ? (int)status : AVERROR_BUG;
}
