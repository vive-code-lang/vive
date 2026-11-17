/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_icecast.h>

typedef struct IceOpen {
    URLContext *h;
    AVBPrint headers;
    AVDictionary *options;
    char auth[1024], host[1024], path[1024];
    int port;
} IceOpen;

static const char *ice_value(IcecastContext *s, unsigned field)
{
    const char *const values[] = { s->name, s->description, s->url, s->genre,
                                   "0", "1", s->content_type, s->user_agent };
    return values[field];
}

bool ff_vive_ice_length(uint64_t ref, uint64_t field, uint64_t *size)
{
    IceOpen *open = (IceOpen *)(uintptr_t)ref;
    const char *value = ice_value(open->h->priv_data, field);
    *size = value ? strlen(value) : 0;
    return true;
}

bool ff_vive_ice_header(uint64_t ref, uint64_t field)
{
    static const char *const keys[] = { "Ice-Name", "Ice-Description", "Ice-URL", "Ice-Genre", "Ice-Public", "Ice-Public" };
    IceOpen *open = (IceOpen *)(uintptr_t)ref;
    av_bprintf(&open->headers, "%s: %s\r\n", keys[field], ice_value(open->h->priv_data, field));
    return true;
}

bool ff_vive_ice_finish_headers(uint64_t ref, uint64_t *status)
{
    IceOpen *open = (IceOpen *)(uintptr_t)ref;
    char *headers;
    if (!av_bprint_is_complete(&open->headers)) {
        av_bprint_finalize(&open->headers, NULL);
        *status = AVERROR(ENOMEM);
    } else {
        int ret = av_bprint_finalize(&open->headers, &headers);
        if (ret >= 0)
            av_dict_set(&open->options, "headers", headers, AV_DICT_DONT_STRDUP_VAL);
        *status = ret;
    }
    return true;
}

bool ff_vive_ice_option(uint64_t ref, uint64_t key, uint64_t value)
{
    static const char *const keys[] = { "method", "auth_type", "chunked_post", "send_expect_100", "content_type", "user_agent" };
    IceOpen *open = (IceOpen *)(uintptr_t)ref;
    IcecastContext *s = open->h->priv_data;
    const char *const values[] = { "PUT", "SOURCE", "basic", "0", "1", "-1", s->content_type, "audio/mpeg", s->user_agent };
    av_dict_set(&open->options, keys[key], values[value], 0);
    return true;
}

bool ff_vive_ice_password(uint64_t ref, uint64_t offset)
{
    IceOpen *open = (IceOpen *)(uintptr_t)ref;
    IcecastContext *s = open->h->priv_data;
    av_free(s->pass);
    s->pass = av_strdup(open->auth + offset);
    return s->pass != NULL;
}

bool ff_vive_ice_open_notice(uint64_t ref, uint64_t kind)
{
    IceOpen *open = (IceOpen *)(uintptr_t)ref;
    if (kind)
        av_log(open->h, AV_LOG_ERROR, "No mountpoint (path) specified!\n");
    else
        av_log(open->h, AV_LOG_WARNING, "Overwriting -password <pass> with URI password!\n");
    return true;
}

bool ff_vive_ice_media_notice(uint64_t ref, uint64_t kind)
{
    URLContext *h = (URLContext *)(uintptr_t)ref;
    static const char *const message[][2] = {
        { "Streaming Ogg but appropriate content type NOT set!\n", "Set it with -content_type application/ogg\n" },
        { "Streaming Opus but appropriate content type NOT set!\n", "Set it with -content_type audio/ogg\n" },
        { "Streaming WebM but appropriate content type NOT set!\n", "Set it with -content_type video/webm\n" },
        { "It seems you are streaming an unsupported format.\n", "It might work, but is not officially supported in Icecast!\n" },
    };
    av_log(h, AV_LOG_WARNING, "%s", message[kind - 2][0]);
    av_log(h, AV_LOG_WARNING, "%s", message[kind - 2][1]);
    return true;
}

bool ff_vive_ice_open_child(uint64_t ref, uint64_t username_size, uint64_t explicit_user,
                            uint64_t tls, uint64_t *status)
{
    IceOpen *open = (IceOpen *)(uintptr_t)ref;
    URLContext *h = open->h;
    IcecastContext *s = h->priv_data;
    char auth[1024], url[1024];
    const char *user = explicit_user ? open->auth : DEFAULT_ICE_USER;
    int user_len = explicit_user ? (int)username_size : (int)strlen(DEFAULT_ICE_USER);
    snprintf(auth, sizeof(auth), "%.*s:%s", user_len, user, s->pass ? s->pass : "");
    ff_url_join(url, sizeof(url), tls ? "https" : "http", auth, open->host, open->port, "%s", open->path);
    *status = ffurl_open_whitelist(&s->hd, url, AVIO_FLAG_READ_WRITE, NULL, &open->options,
                                   h->protocol_whitelist, h->protocol_blacklist, h);
    return true;
}

bool ff_vive_ice_write_child(uint64_t ref, const uint8_t *src, size_t size, uint64_t *status)
{
    IcecastContext *s = ((URLContext *)(uintptr_t)ref)->priv_data;
    *status = ffurl_write(s->hd, src, (int)size);
    return true;
}

bool ff_vive_ice_close_child(uint64_t ref)
{
    IcecastContext *s = ((URLContext *)(uintptr_t)ref)->priv_data;
    ffurl_closep(&s->hd);
    return true;
}

static int icecast_open(URLContext *h, const char *uri, int flags)
{
    IcecastContext *s = h->priv_data;
    IceOpen open = { .h = h };
    uint64_t status;
    av_bprint_init(&open.headers, 0, AV_BPRINT_SIZE_AUTOMATIC);
    av_url_split(NULL, 0, open.auth, sizeof(open.auth), open.host, sizeof(open.host),
                 &open.port, open.path, sizeof(open.path), uri);
    bool ok = vive_url_icecast_open((uintptr_t)&open, (const uint8_t *)open.auth, strlen(open.auth),
                                   (const uint8_t *)open.path, strlen(open.path), flags & AVIO_FLAG_READ,
                                   !!s->legacy_icecast, !!s->public, !!s->tls, s->pass != NULL,
                                   AVERROR(ENOSYS), AVERROR(ENOMEM), AVERROR(EIO), &status);
    av_dict_free(&open.options);
    return ok ? (int)status : AVERROR_BUG;
}

static int icecast_write(URLContext *h, const uint8_t *src, int size)
{
    IcecastContext *s = h->priv_data;
    uint64_t status;
    int started = s->send_started;
    s->send_started = 1;
    return vive_url_icecast_write((uintptr_t)h, src, size, started, s->content_type != NULL,
                                  &status) ? (int)status : AVERROR_BUG;
}

static int icecast_close(URLContext *h)
{
    return vive_url_icecast_close((uintptr_t)h) ? 0 : AVERROR_BUG;
}
