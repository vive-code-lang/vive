/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

typedef struct HttpHead {
    URLContext *h;
    HTTPContext *s;
    char *line;
} HttpHead;

bool ff_vive_http_numeric(uint64_t ref, uint64_t field, uint64_t value)
{
    HttpHead *j = (HttpHead *)(uintptr_t)ref;
    HTTPContext *s = j->s;
    switch (field) {
    case 0: s->end_header = value; break;
    case 1: s->willclose = value; break;
    case 2: s->filesize = value; break;
    case 3: s->chunksize = value; break;
    case 4: s->off = value; break;
    case 5: s->range_end = value; break;
    case 6: s->filesize_from_content_range = value; break;
    case 7: j->h->is_streamed = value; break;
    case 8: s->is_akamai = value; break;
    case 9: s->is_mediagateway = value; break;
    case 10: s->icy_metaint = value; break;
    case 11: s->expires = value; break;
    case 12: s->retry_after = value; break;
    case 13: s->initial_requests = value; break;
    }
    return true;
}

bool ff_vive_http_method_info(uint64_t ref, uint64_t event, uint64_t start)
{
    HttpHead *j = (HttpHead *)(uintptr_t)ref;
    const char *text = j->line + start;
    const char *automatic = j->h->flags & AVIO_FLAG_READ ? "POST" : "GET";
    switch (event) {
    case 0: av_log(j->h, AV_LOG_TRACE, "Received method: %s\n", text); break;
    case 1: av_log(j->h, AV_LOG_ERROR, "Received and expected HTTP method do not match. (%s expected, %s received)\n", j->s->method, text); break;
    case 2: av_log(j->h, AV_LOG_TRACE, "Autodetected %s HTTP method\n", automatic); break;
    case 3: av_log(j->h, AV_LOG_ERROR, "Received and autodetected HTTP method did not match (%s autodetected %s received)\n", automatic, text); break;
    case 4: av_log(j->h, AV_LOG_TRACE, "Requested resource: %s\n", text); break;
    case 5: av_log(j->h, AV_LOG_ERROR, "Malformed HTTP version string.\n"); break;
    case 6: av_log(j->h, AV_LOG_TRACE, "HTTP version string: %s\n", text); break;
    }
    return true;
}

bool ff_vive_http_save_method(uint64_t ref, uint64_t start)
{
    HttpHead *j = (HttpHead *)(uintptr_t)ref;
    return (j->s->method = av_strdup(j->line + start)) != NULL;
}

bool ff_vive_http_save_resource(uint64_t ref, uint64_t start)
{
    HttpHead *j = (HttpHead *)(uintptr_t)ref;
    return (j->s->resource = av_strdup(j->line + start)) != NULL;
}

bool ff_vive_http_save_status(uint64_t ref, uint64_t version, uint64_t code)
{
    HttpHead *j = (HttpHead *)(uintptr_t)ref;
    av_freep(&j->s->http_version);
    j->s->http_version = av_strndup(j->line + version, 3);
    j->s->http_code = (int)code;
    av_log(j->h, AV_LOG_TRACE, "http_code=%d\n", j->s->http_code);
    return true;
}

bool ff_vive_http_status_warning(uint64_t ref, uint64_t start, uint64_t code)
{
    HttpHead *j = (HttpHead *)(uintptr_t)ref;
    av_log(j->h, AV_LOG_WARNING, "HTTP error %d %s\n", (int)code, j->line + start);
    return true;
}

static int http_store_icy_header(HTTPContext *s, const char *tag, const char *value)
{
    size_t prefix = s->icy_metadata_headers ? strlen(s->icy_metadata_headers) : 0;
    size_t tn = strlen(tag), vn = strlen(value), size = prefix + tn + vn + 4;
    uint64_t end;
    av_dict_set(&s->metadata, tag, value, 0);
    int ret = av_reallocp(&s->icy_metadata_headers, size);
    if (ret < 0) return ret;
    return vive_url_http_icy_line((const uint8_t *)tag, tn, (const uint8_t *)value, vn,
                                   (uint8_t *)s->icy_metadata_headers, size, prefix, &end) ? 0 : AVERROR_BUG;
}

bool ff_vive_http_text_field(uint64_t ref, uint64_t field, uint64_t start, uint64_t *status)
{
    HttpHead *j = (HttpHead *)(uintptr_t)ref;
    HTTPContext *s = j->s;
    const char *p = j->line + start;
    *status = 0;
    switch (field) {
    case 1: *status = parse_location(s, p); break;
    case 6:
    case 7: ff_http_auth_handle_header(&s->auth_state, j->line, p); break;
    case 8: ff_http_auth_handle_header(&s->proxy_auth_state, j->line, p); break;
    case 11: av_free(s->mime_type); s->mime_type = av_get_token(&p, ";"); break;
    case 12:
        if (parse_cookie(s, p, &s->cookie_dict))
            av_log(j->h, AV_LOG_WARNING, "Unable to parse '%s'\n", p);
        break;
    case 14: *status = http_store_icy_header(s, j->line, p); break;
    case 15:
#if CONFIG_ZLIB
        s->compressed = 1;
        inflateEnd(&s->inflate_stream);
        if (inflateInit2(&s->inflate_stream, 32 + 15) != Z_OK) {
            av_log(j->h, AV_LOG_WARNING, "Error during zlib initialisation: %s\n", s->inflate_stream.msg);
            *status = AVERROR(ENOSYS);
        } else if (zlibCompileFlags() & (1 << 17)) {
            av_log(j->h, AV_LOG_WARNING, "Your zlib was compiled without gzip support.\n");
            *status = AVERROR(ENOSYS);
        }
#else
        av_log(j->h, AV_LOG_WARNING, "Compressed (%s) content, need zlib with gzip support\n", p);
        *status = AVERROR(ENOSYS);
#endif
        break;
    case 19: av_log(j->h, AV_LOG_WARNING, "Unknown content coding: %s\n", p); break;
    }
    return true;
}

bool ff_vive_http_date_field(uint64_t ref, uint64_t start, uint64_t *valid, uint64_t *epoch)
{
    HttpHead *j = (HttpHead *)(uintptr_t)ref;
    struct tm date = {0};
    *valid = parse_http_date(j->line + start, &date) == 0;
    *epoch = *valid ? av_timegm(&date) : 0;
    return true;
}

bool ff_vive_http_wall_seconds(uint64_t *current) { *current = time(NULL); return true; }
bool ff_vive_http_now_seconds(uint64_t *current) { *current = av_gettime() / 1000000; return true; }

static int process_line(URLContext *h, char *line, int count, int *parsed)
{
    HTTPContext *s = h->priv_data;
    HttpHead j = {h, s, line};
    uint64_t status, code;
    if (!vive_url_http_process_line((uintptr_t)&j, (uint8_t *)line, strlen(line),
                                    (const uint8_t *)s->method, s->method ? strlen(s->method) : 0, s->method != NULL,
                                    count, s->is_connected_server, h->flags & AVIO_FLAG_READ, s->auth_state.auth_type,
                                    s->proxy_auth_state.auth_type, s->filesize, s->seekable, s->is_akamai, s->expires,
                                    ULONG_MAX, AVERROR(ENOMEM), AVERROR(EIO), &status, &code)) return AVERROR_BUG;
    *parsed = code;
    return (int)status;
}

bool ff_vive_http_reset_headers(uint64_t ref)
{
    HTTPContext *s = ((HttpHead *)(uintptr_t)ref)->s;
    av_freep(&s->new_location);
    s->expires = 0;
    s->chunksize = s->filesize_from_content_range = UINT64_MAX;
    return true;
}

bool ff_vive_http_header_line(uint64_t ref, uint64_t *status)
{
    HttpHead *j = (HttpHead *)(uintptr_t)ref;
    int ret = http_get_line(j->s, j->line, MAX_URL_SIZE);
    if (ret < 0) av_log(j->h, AV_LOG_ERROR, "Error reading HTTP response: %s\n", av_err2str(ret));
    else av_log(j->h, AV_LOG_TRACE, "header='%s'\n", j->line);
    *status = ret;
    return true;
}

bool ff_vive_http_process_header(uint64_t ref, uint64_t count, uint64_t *status, uint64_t *parsed)
{
    HttpHead *j = (HttpHead *)(uintptr_t)ref;
    int code = 0;
    *status = process_line(j->h, j->line, count, &code);
    *parsed = code;
    return true;
}

bool ff_vive_http_final_headers(uint64_t ref, uint64_t *ranged, uint64_t *size, uint64_t *seekable, uint64_t *gateway, uint64_t *streamed)
{
    HttpHead *j = (HttpHead *)(uintptr_t)ref;
    *ranged = j->s->filesize_from_content_range; *size = j->s->filesize;
    *seekable = j->s->seekable; *gateway = j->s->is_mediagateway; *streamed = j->h->is_streamed;
    return true;
}

bool ff_vive_http_merge_cookies(uint64_t ref)
{
    HTTPContext *s = ((HttpHead *)(uintptr_t)ref)->s;
    cookie_string(s->cookie_dict, &s->cookies);
    av_dict_free(&s->cookie_dict);
    return true;
}

static int http_read_header(URLContext *h)
{
    HTTPContext *s = h->priv_data;
    char line[MAX_URL_SIZE];
    HttpHead j = {h, s, line};
    uint64_t status, count;
    if (!vive_url_http_headers((uintptr_t)&j, s->line_count, &status, &count)) return AVERROR_BUG;
    s->line_count = count;
    return (int)status;
}
