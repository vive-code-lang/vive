/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

typedef struct HttpConnect {
    URLContext *h;
    HTTPContext *s;
    AVDictionary **options;
    const char *cached;
} HttpConnect;

bool ff_vive_http_cached(uint64_t ref, uint64_t *present)
{
    HttpConnect *io = (HttpConnect *)(uintptr_t)ref;
    AVDictionaryEntry *e = av_dict_get(io->s->redirect_cache, io->s->location, NULL, AV_DICT_MATCH_CASE);
    uint64_t pos = 0;
    if (e && !vive_url_http_cached((const uint8_t *)e->value, strlen(e->value), time(NULL), &pos)) return false;
    io->cached = pos ? e->value + pos : NULL;
    *present = pos != 0;
    return true;
}

bool ff_vive_http_use_cached(uint64_t ref)
{
    HttpConnect *io = (HttpConnect *)(uintptr_t)ref;
    av_free(io->s->location);
    io->s->location = av_strdup(io->cached);
    return io->s->location != NULL;
}

bool ff_vive_http_open_attempt(uint64_t ref, uint64_t *auth, uint64_t *offset)
{
    HttpConnect *io = (HttpConnect *)(uintptr_t)ref;
    av_dict_copy(io->options, io->s->chained_options, 0);
    *auth = io->s->auth_state.auth_type;
    *offset = io->s->off;
    return true;
}

bool ff_vive_http_connect_lower(uint64_t ref, uint64_t *status)
{
    HttpConnect *io = (HttpConnect *)(uintptr_t)ref;
    *status = http_open_cnx_internal(io->h, io->options);
    return true;
}

bool ff_vive_http_reconnect_error(uint64_t ref, uint64_t error, uint64_t *yes)
{
    HTTPContext *s = ((HttpConnect *)(uintptr_t)ref)->s;
    const char *list = s->reconnect_on_http_error;
    uint8_t scratch[21];
    return vive_url_http_reconnect_error(error, s->http_code, s->reconnect_on_network_error,
                                         (const uint8_t *)list, list ? strlen(list) : 0,
                                         scratch, sizeof(scratch), yes);
}

bool ff_vive_http_retry_after(uint64_t ref, uint64_t *enabled, uint64_t *seconds)
{
    HTTPContext *s = ((HttpConnect *)(uintptr_t)ref)->s;
    *enabled = s->respect_retry_after; *seconds = s->retry_after;
    return true;
}

bool ff_vive_http_clear_retry_after(uint64_t ref)
{
    HTTPContext *s = ((HttpConnect *)(uintptr_t)ref)->s;
    s->retry_after = 0; s->nb_retries++;
    return true;
}

bool ff_vive_http_wait_retry(uint64_t ref, uint64_t off, uint64_t delay, uint64_t *status)
{
    URLContext *h = ((HttpConnect *)(uintptr_t)ref)->h;
    av_log(h, AV_LOG_WARNING, "Will reconnect at %"PRIu64" in %d second(s).\n", off, (int)delay);
    *status = ff_network_sleep_interruptible(1000000U * (unsigned)delay, &h->interrupt_callback);
    return true;
}

bool ff_vive_http_restored_offset(uint64_t ref, uint64_t offset)
{
    ((HttpConnect *)(uintptr_t)ref)->s->off = offset;
    return true;
}

bool ff_vive_http_count_reconnect(uint64_t ref)
{
    ((HttpConnect *)(uintptr_t)ref)->s->nb_reconnects++;
    return true;
}

bool ff_vive_http_close_lower(uint64_t ref)
{
    ffurl_closep(&((HttpConnect *)(uintptr_t)ref)->s->hd);
    return true;
}

bool ff_vive_http_response(uint64_t ref, uint64_t *code, uint64_t *auth, uint64_t *stale,
                           uint64_t *proxy, uint64_t *proxy_stale, uint64_t *moved)
{
    HTTPContext *s = ((HttpConnect *)(uintptr_t)ref)->s;
    *code = s->http_code; *auth = s->auth_state.auth_type; *stale = s->auth_state.stale;
    *proxy = s->proxy_auth_state.auth_type; *proxy_stale = s->proxy_auth_state.stale; *moved = s->new_location != NULL;
    return true;
}

bool ff_vive_http_expiry(uint64_t ref, uint64_t *expiry, uint64_t *now, uint64_t *count)
{
    HTTPContext *s = ((HttpConnect *)(uintptr_t)ref)->s;
    *expiry = s->expires; *now = time(NULL); *count = av_dict_count(s->redirect_cache);
    return true;
}

bool ff_vive_http_set_expiry(uint64_t ref, uint64_t value)
{
    ((HttpConnect *)(uintptr_t)ref)->s->expires = (int64_t)value;
    return true;
}

bool ff_vive_http_remember(uint64_t ref, uint64_t expiry)
{
    HTTPContext *s = ((HttpConnect *)(uintptr_t)ref)->s;
    char *entry = av_asprintf("%"PRId64";%s", (int64_t)expiry, s->new_location);
    if (entry) av_dict_set(&s->redirect_cache, s->location, entry, AV_DICT_MATCH_CASE | AV_DICT_DONT_STRDUP_VAL);
    return true;
}

bool ff_vive_http_change_location(uint64_t ref)
{
    HTTPContext *s = ((HttpConnect *)(uintptr_t)ref)->s;
    av_free(s->location);
    s->location = s->new_location; s->new_location = NULL; s->nb_redirects++;
    memset(&s->auth_state, 0, sizeof(s->auth_state));
    return true;
}

bool ff_vive_http_response_code(uint64_t ref, uint64_t *code)
{
    *code = ((HttpConnect *)(uintptr_t)ref)->s->http_code;
    return true;
}

static int http_open_cnx(URLContext *h, AVDictionary **options)
{
    HttpConnect io = {h, h->priv_data, options, NULL};
    HTTPContext *s = io.s;
    uint64_t status;
    return vive_url_http_connect((uintptr_t)&io, s->max_redirects, s->reconnect_delay_max, s->reconnect_max_retries,
                                 s->reconnect_delay_total_max, s->off, AVERROR(EIO), AVERROR(ENOMEM), AVERROR(ETIMEDOUT),
                                 &status) ? (int)status : AVERROR_BUG;
}
