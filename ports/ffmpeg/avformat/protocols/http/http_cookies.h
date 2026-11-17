/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

typedef struct HttpCookie {
    HTTPContext *s;
    AVDictionary **jar;
    AVDictionary *attrs;
    const AVDictionaryEntry *first;
    const char *raw, *path, *host;
    AVBPrint *header;
} HttpCookie;

bool ff_vive_http_cookie_attr(uint64_t ref, uint64_t key, uint64_t n, uint64_t value, uint64_t m, uint64_t present, uint64_t *result)
{
    HttpCookie *c = (HttpCookie *)(uintptr_t)ref;
    char *k = av_strndup(c->raw + key, n), *v = present ? av_strndup(c->raw + value, m) : NULL;
    if (!k || (present && !v)) {
        av_free(k); av_free(v); *result = AVERROR(ENOMEM);
    } else *result = av_dict_set(&c->attrs, k, v, AV_DICT_DONT_STRDUP_KEY | AV_DICT_DONT_STRDUP_VAL);
    return true;
}

bool ff_vive_http_cookie_props(uint64_t ref, uint64_t *first, uint64_t *valid, uint64_t *epoch)
{
    HttpCookie *c = (HttpCookie *)(uintptr_t)ref;
    const AVDictionaryEntry *expiry = av_dict_get(c->attrs, "expires", NULL, 0);
    struct tm date = {0};
    c->first = av_dict_iterate(c->attrs, NULL);
    *first = c->first && c->first->value;
    *valid = expiry && expiry->value && parse_http_date(expiry->value, &date) == 0;
    *epoch = *valid ? av_timegm(&date) : 0;
    return true;
}
bool ff_vive_http_cookie_store(uint64_t ref, uint64_t equals, uint64_t *status)
{
    HttpCookie *c = (HttpCookie *)(uintptr_t)ref;
    char *name = av_strndup(c->raw, equals);
    *status = name ? 0 : AVERROR(ENOMEM);
    if (name) av_dict_set(c->jar, name, c->raw + equals, AV_DICT_DONT_STRDUP_KEY);
    return true;
}
bool ff_vive_http_cookie_emit(uint64_t ref, uint64_t *status)
{
    HttpCookie *c = (HttpCookie *)(uintptr_t)ref;
    const AVDictionaryEntry *d = av_dict_get(c->attrs, "domain", NULL, 0), *p = av_dict_get(c->attrs, "path", NULL, 0);
    const char *domain = d ? d->value : "", *path = p ? p->value : "";
    uint64_t allowed;
    if (!vive_url_http_cookie_scope((const uint8_t *)c->path, strlen(c->path), (const uint8_t *)c->host, strlen(c->host),
                                     (const uint8_t *)path, strlen(path), (const uint8_t *)domain, strlen(domain), &allowed)) return false;
    if (allowed) av_bprintf(c->header, "%s%s=%s", c->header->len ? "; " : "", c->first->key, c->first->value);
    *status = av_bprint_is_complete(c->header) ? 0 : AVERROR(ENOMEM);
    return true;
}
bool ff_vive_http_cookie_warn(uint64_t ref)
{
    HttpCookie *c = (HttpCookie *)(uintptr_t)ref;
    av_log(c->s, AV_LOG_WARNING, "Unable to parse '%s'\n", c->raw);
    return true;
}
static int http_cookie_line(HttpCookie *c, int emit)
{
    uint64_t status;
    bool ok = vive_url_http_cookie((uintptr_t)c, (const uint8_t *)c->raw, strlen(c->raw), emit, AVERROR(EINVAL), &status);
    av_dict_free(&c->attrs);
    return ok ? (int)status : AVERROR_BUG;
}
static int parse_cookie(HTTPContext *s, const char *value, AVDictionary **cookies)
{
    HttpCookie c = {.s = s, .jar = cookies, .raw = value};
    return http_cookie_line(&c, 0);
}
bool ff_vive_http_cookie_apply(uint64_t ref, uint64_t start, uint64_t size, uint64_t *result)
{
    HttpCookie *root = (HttpCookie *)(uintptr_t)ref;
    HttpCookie c = *root;
    char *text = av_strndup(root->raw + start, size);
    c.raw = text;
    *result = text ? http_cookie_line(&c, 1) : AVERROR(ENOMEM);
    av_free(text);
    return true;
}
static int get_cookies(HTTPContext *s, char **out, const char *path, const char *domain)
{
    av_dict_free(&s->cookie_dict);
    if (!s->cookies) return 0;
    AVBPrint b;
    HttpCookie c = {.s = s, .jar = &s->cookie_dict, .raw = s->cookies, .path = path, .host = domain, .header = &b};
    uint64_t status;
    av_bprint_init(&b, 0, AV_BPRINT_SIZE_UNLIMITED);
    bool ok = vive_url_http_cookies((uintptr_t)&c, (const uint8_t *)c.raw, strlen(c.raw), &status);
    *out = NULL;
    int ret = av_bprint_finalize(&b, b.len ? out : NULL);
    return ok ? ((int)status < 0 ? (int)status : ret) : AVERROR_BUG;
}

typedef struct HttpCookieString { AVDictionary *dict; const AVDictionaryEntry *entry; AVBPrint bytes; } HttpCookieString;
bool ff_vive_http_cookie_entry(uint64_t ref, uint64_t *found)
{
    HttpCookieString *j = (HttpCookieString *)(uintptr_t)ref;
    *found = (j->entry = av_dict_iterate(j->dict, j->entry)) != NULL;
    return true;
}
bool ff_vive_http_cookie_part(uint64_t ref, uint64_t value)
{
    HttpCookieString *j = (HttpCookieString *)(uintptr_t)ref;
    const char *s = value ? j->entry->value : j->entry->key;
    av_bprint_append_data(&j->bytes, s, strlen(s));
    return true;
}
bool ff_vive_http_cookie_separator(uint64_t ref, const uint8_t *p, size_t n)
{
    av_bprint_append_data(&((HttpCookieString *)(uintptr_t)ref)->bytes, (const char *)p, n);
    return true;
}
static int cookie_string(AVDictionary *dict, char **out)
{
    HttpCookieString j = {.dict = dict};
    av_bprint_init(&j.bytes, 0, AV_BPRINT_SIZE_UNLIMITED);
    bool ok = vive_url_http_cookie_string((uintptr_t)&j);
    av_freep(out);
    int ret = av_bprint_finalize(&j.bytes, out);
    return ok ? ret : AVERROR_BUG;
}
