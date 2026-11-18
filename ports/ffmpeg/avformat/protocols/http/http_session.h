/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

typedef struct HttpSession {
    URLContext *h;
    HTTPContext *s;
    const char *uri;
    AVDictionary **options;
    const char *old_proto, *new_proto, *old_host, *new_host;
    int old_port, new_port;
} HttpSession;

static int http_listen(URLContext *h, const char *uri, int flags, AVDictionary **options);

bool ff_vive_http_session_initial(uint64_t ref, uint64_t streamed, uint64_t initial)
{
    HttpSession *j = (HttpSession *)(uintptr_t)ref;
    j->h->is_streamed = streamed;
    j->s->initial_requests = initial;
    j->s->filesize = UINT64_MAX;
    return true;
}
bool ff_vive_http_session_uri(uint64_t ref, uint64_t which, uint64_t replace)
{
    HttpSession *j = (HttpSession *)(uintptr_t)ref;
    char **slot = which ? &j->s->uri : &j->s->location;
    if (replace) av_free(*slot);
    return (*slot = av_strdup(j->uri)) != NULL;
}
bool ff_vive_http_session_options(uint64_t ref)
{
    HttpSession *j = (HttpSession *)(uintptr_t)ref;
    if (j->options) av_dict_copy(&j->s->chained_options, *j->options, 0);
    return true;
}
bool ff_vive_http_session_crlf(uint64_t ref, uint64_t *status)
{
    HttpSession *j = (HttpSession *)(uintptr_t)ref;
    char **header = &j->s->headers;
    size_t size = strlen(*header);
    av_log(j->h, AV_LOG_WARNING, "No trailing CRLF found in HTTP header. Adding it.\n");
    int ret = av_reallocp(header, size + 3);
    if (ret >= 0) memcpy(*header + size, "\r\n", 3);
    *status = ret;
    return true;
}
bool ff_vive_http_session_open(uint64_t ref, uint64_t listen, uint64_t *status)
{
    HttpSession *j = (HttpSession *)(uintptr_t)ref;
    *status = listen ? http_listen(j->h, j->uri, j->h->flags, j->options) : http_open_cnx(j->h, j->options);
    return true;
}
bool ff_vive_http_session_cleanup(uint64_t ref)
{
    HTTPContext *s = ((HttpSession *)(uintptr_t)ref)->s;
    av_dict_free(&s->chained_options); av_dict_free(&s->cookie_dict); av_dict_free(&s->redirect_cache);
    av_freep(&s->new_location); av_freep(&s->uri);
    return true;
}
bool ff_vive_http_session_shutdown(uint64_t ref, uint64_t *status)
{
    URLContext *h = ((HttpSession *)(uintptr_t)ref)->h;
    *status = http_shutdown(h, h->flags);
    return true;
}
bool ff_vive_http_session_willclose(uint64_t ref, uint64_t *yes)
{
    *yes = ((HttpSession *)(uintptr_t)ref)->s->willclose;
    return true;
}
bool ff_vive_http_session_reset(uint64_t ref)
{
    HTTPContext *s = ((HttpSession *)(uintptr_t)ref)->s;
    s->end_chunked_post = s->chunkend = s->off = s->icy_data_read = 0;
    return true;
}
bool ff_vive_http_session_apply(uint64_t ref, uint64_t *status)
{
    HttpSession *j = (HttpSession *)(uintptr_t)ref;
    *status = av_opt_set_dict(j->s, j->options);
    return true;
}
bool ff_vive_http_session_new(uint64_t ref, uint64_t *status)
{
    HttpSession *j = (HttpSession *)(uintptr_t)ref;
    AVDictionary *options = NULL;
    av_log(j->s, AV_LOG_INFO, "Opening '%s' for %s\n", j->uri, j->h->flags & AVIO_FLAG_WRITE ? "writing" : "reading");
    *status = http_open_cnx(j->h, &options);
    av_dict_free(&options);
    return true;
}
bool ff_vive_http_reuse_notice(uint64_t ref, uint64_t changed)
{
    HttpSession *j = (HttpSession *)(uintptr_t)ref;
    if (!changed) av_log(j->h, AV_LOG_INFO, "Cannot reuse HTTP connection for different protocol %s vs %s\n", j->old_proto, j->new_proto);
    else av_log(j->h, AV_LOG_INFO, "Cannot reuse HTTP connection for different host: %s:%d != %s:%d\n", j->old_host, j->old_port, j->new_host, j->new_port);
    return true;
}
int ff_http_do_new_request2(URLContext *h, const char *uri, AVDictionary **options)
{
    HttpSession j = {h, h->priv_data, uri, options};
    char p1[10], p2[10], h1[1024], h2[1024];
    const char *scheme = h->prot ? h->prot->name : "";
    uint64_t allowed, status;
    if (!vive_url_http_scheme((const uint8_t *)scheme, strlen(scheme), &allowed)) return AVERROR_BUG;
    if (!allowed) return AVERROR(EINVAL);
    av_url_split(p1, sizeof(p1), NULL, 0, h1, sizeof(h1), &j.old_port, NULL, 0, j.s->location);
    av_url_split(p2, sizeof(p2), NULL, 0, h2, sizeof(h2), &j.new_port, NULL, 0, uri);
    j.old_proto = p1; j.new_proto = p2; j.old_host = h1; j.new_host = h2;
    return vive_url_http_reuse((uintptr_t)&j, (const uint8_t *)p1, strlen(p1), (const uint8_t *)p2, strlen(p2),
                               (const uint8_t *)h1, strlen(h1), (const uint8_t *)h2, strlen(h2), j.old_port, j.new_port,
                               j.s->end_chunked_post, AVERROR(EINVAL), AVERROR_EOF, AVERROR(ENOMEM), &status) ? (int)status : AVERROR_BUG;
}

static int http_open(URLContext *h, const char *uri, int flags, AVDictionary **options)
{
    HttpSession j = {h, h->priv_data, uri, options};
    HTTPContext *s = j.s;
    uint64_t status;
    return vive_url_http_open((uintptr_t)&j, (const uint8_t *)s->headers, s->headers ? strlen(s->headers) : 0,
                              s->headers != NULL, s->seekable, s->initial_request_size, s->listen, AVERROR(ENOMEM), &status)
        ? (int)status : AVERROR_BUG;
}
bool ff_vive_http_close_inflater(uint64_t ref)
{
#if CONFIG_ZLIB
    HTTPContext *s = ((HttpSession *)(uintptr_t)ref)->s;
    inflateEnd(&s->inflate_stream);
    av_freep(&s->inflate_buffer);
#endif
    return true;
}
bool ff_vive_http_close_transport(uint64_t ref)
{
    HTTPContext *s = ((HttpSession *)(uintptr_t)ref)->s;
    ffurl_closep(&s->hd);
    return true;
}
static int http_close(URLContext *h)
{
    HttpSession j = {h, h->priv_data};
    HTTPContext *s = j.s;
    uint64_t status;
    bool ok = vive_url_http_close((uintptr_t)&j, s->hd != NULL, s->end_chunked_post, &status);
    av_log(h, AV_LOG_DEBUG, "Statistics: %d connection%s, %d request%s, %d retr%s, %d reconnection%s, %d redirect%s\n",
           s->nb_connections, s->nb_connections == 1 ? "" : "s", s->nb_requests, s->nb_requests == 1 ? "" : "s",
           s->nb_retries, s->nb_retries == 1 ? "y" : "ies", s->nb_reconnects, s->nb_reconnects == 1 ? "" : "s",
           s->nb_redirects, s->nb_redirects == 1 ? "" : "s");
    if (s->nb_requests > 0)
        av_log(h, AV_LOG_DEBUG, "Latency: %.2f ms avg, %.2f ms max\n", 1e-3 * s->sum_latency / s->nb_requests, 1e-3 * s->max_latency);
    return ok ? (int)status : AVERROR_BUG;
}
bool ff_vive_http_child_short_seek(uint64_t ref, uint64_t *status)
{
    HTTPContext *s = ((URLContext *)(uintptr_t)ref)->priv_data;
    *status = ffurl_get_short_seek(s->hd);
    return true;
}
static int http_get_short_seek(URLContext *h)
{
    HTTPContext *s = h->priv_data;
    uint64_t status;
    return vive_url_http_short_seek((uintptr_t)h, s->short_seek_size, &status) ? (int)status : AVERROR_BUG;
}
