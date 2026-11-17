/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

typedef struct HttpRequest {
    URLContext *h;
    HTTPContext *s;
    const char *method, *path, *local, *host, *auth, *proxy_auth;
    char *credential, *proxy_credential, *cookies;
    AVBPrint bytes;
} HttpRequest;

bool ff_vive_http_request_text(uint64_t ref, const uint8_t *text, size_t length)
{
    if (length) av_bprint_append_data(&((HttpRequest *)(uintptr_t)ref)->bytes, (const char *)text, length);
    return true;
}

bool ff_vive_http_request_value(uint64_t ref, uint64_t field)
{
    HttpRequest *r = (HttpRequest *)(uintptr_t)ref;
    const char *fields[] = {r->method, r->s->user_agent, r->s->referer, r->host, r->s->content_type,
                            r->cookies, r->credential, r->proxy_credential};
    av_bprintf(&r->bytes, "%s", fields[field]);
    return true;
}

bool ff_vive_http_request_number(uint64_t ref, uint64_t value, uint64_t sign)
{
    HttpRequest *r = (HttpRequest *)(uintptr_t)ref;
    if (sign) av_bprintf(&r->bytes, "%"PRId64, (int64_t)value);
    else av_bprintf(&r->bytes, "%"PRIu64, value);
    return true;
}

bool ff_vive_http_request_method(uint64_t ref, uint64_t selected)
{
    HttpRequest *r = (HttpRequest *)(uintptr_t)ref;
    const char *options[] = {r->s->method, "POST", "GET"};
    r->method = options[selected];
    return true;
}

bool ff_vive_http_request_fixed(uint64_t ref)
{
    ((HttpRequest *)(uintptr_t)ref)->s->chunked_post = 0;
    return true;
}

bool ff_vive_http_request_auth(uint64_t ref, uint64_t *has_auth, uint64_t *has_proxy)
{
    HttpRequest *r = (HttpRequest *)(uintptr_t)ref;
    r->credential = ff_http_auth_create_response(&r->s->auth_state, r->auth, r->local, r->method);
    r->proxy_credential = ff_http_auth_create_response(&r->s->proxy_auth_state, r->proxy_auth, r->local, r->method);
    *has_auth = r->credential != NULL; *has_proxy = r->proxy_credential != NULL;
    return true;
}

bool ff_vive_http_request_cookie(uint64_t ref, uint64_t *found)
{
    HttpRequest *r = (HttpRequest *)(uintptr_t)ref;
    *found = get_cookies(r->s, &r->cookies, r->path, r->host) == 0 && r->cookies != NULL;
    return true;
}

bool ff_vive_http_request_done(uint64_t ref, uint64_t *complete)
{
    HttpRequest *r = (HttpRequest *)(uintptr_t)ref;
    av_log(r->h, AV_LOG_DEBUG, "request: %s\n", r->bytes.str);
    *complete = av_bprint_is_complete(&r->bytes);
    if (!*complete) av_log(r->h, AV_LOG_ERROR, "overlong headers\n");
    return true;
}

bool ff_vive_http_transmit(uint64_t ref, uint64_t body, uint64_t *status)
{
    HttpRequest *r = (HttpRequest *)(uintptr_t)ref;
    *status = body ? ffurl_write(r->s->hd, r->s->post_data, r->s->post_datalen)
                   : ffurl_write(r->s->hd, (uint8_t *)r->bytes.str, r->bytes.len);
    return true;
}

bool ff_vive_http_reset_response(uint64_t ref)
{
    HTTPContext *s = ((HttpRequest *)(uintptr_t)ref)->s;
    s->buf_ptr = s->buf_end = s->buffer;
    s->line_count = s->off = s->icy_data_read = 0;
    s->filesize = UINT64_MAX;
    s->willclose = s->end_chunked_post = s->end_header = 0;
#if CONFIG_ZLIB
    s->compressed = 0;
#endif
    return true;
}

bool ff_vive_http_pretend_ok(uint64_t ref)
{
    ((HttpRequest *)(uintptr_t)ref)->s->http_code = 200;
    return true;
}

bool ff_vive_http_read_response(uint64_t ref, uint64_t *status, uint64_t *elapsed)
{
    HttpRequest *r = (HttpRequest *)(uintptr_t)ref;
    int64_t begin = av_gettime();
    *status = http_read_header(r->h);
    *elapsed = av_gettime() - begin;
    return true;
}

bool ff_vive_http_record_latency(uint64_t ref, uint64_t elapsed)
{
    HTTPContext *s = ((HttpRequest *)(uintptr_t)ref)->s;
    s->nb_requests++;
    s->sum_latency += (int64_t)elapsed;
    s->max_latency = FFMAX(s->max_latency, (int64_t)elapsed);
    return true;
}

bool ff_vive_http_response_offset(uint64_t ref, uint64_t *moved, uint64_t *off)
{
    HTTPContext *s = ((HttpRequest *)(uintptr_t)ref)->s;
    *moved = s->new_location != NULL; *off = s->off;
    return true;
}

bool ff_vive_http_request_redirect_offset(uint64_t ref, uint64_t offset)
{
    ((HttpRequest *)(uintptr_t)ref)->s->off = offset;
    return true;
}

bool ff_vive_http_bad_offset(uint64_t ref, uint64_t expected, uint64_t actual)
{
    av_log(((HttpRequest *)(uintptr_t)ref)->h, AV_LOG_ERROR, "Unexpected offset: expected %"PRIu64", got %"PRIu64"\n", expected, actual);
    return true;
}

static int http_connect(URLContext *h, const char *path, const char *local_path, const char *hoststr,
                        const char *auth, const char *proxyauth)
{
    HTTPContext *s = h->priv_data;
    HttpRequest r = { .h = h, .s = s, .path = path, .local = local_path, .host = hoststr, .auth = auth, .proxy_auth = proxyauth };
    uint8_t scratch[1024];
    uint64_t status;
    av_bprint_init_for_buffer(&r.bytes, s->buffer, sizeof(s->buffer));
    bool ok = vive_url_http_request((uintptr_t)&r, (const uint8_t *)path, strlen(path), (const uint8_t *)s->headers,
                                    s->headers ? strlen(s->headers) : 0, scratch, sizeof(scratch), h->flags,
                                    s->post_data != NULL, s->post_datalen, s->chunked_post, s->method != NULL,
                                    auth && *auth, s->auth_state.auth_type, s->http_code, s->send_expect_100,
                                    s->referer != NULL, s->content_type != NULL, s->cookies != NULL, s->icy,
                                    s->multiple_requests, s->off, s->end_off, s->seekable, s->initial_requests,
                                    s->initial_request_size, s->request_size, AVERROR(EINVAL), AVERROR(EIO), &status);
    av_free(r.credential); av_free(r.proxy_credential); av_free(r.cookies);
    return ok ? (int)status : AVERROR_BUG;
}
