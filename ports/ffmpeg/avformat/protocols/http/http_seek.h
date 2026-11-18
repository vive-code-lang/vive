/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

typedef struct HttpSeek {
    URLContext *h, *old;
    HTTPContext *s;
    size_t saved;
    uint8_t bytes[BUFFER_SIZE];
} HttpSeek;

bool ff_vive_http_seek_offset(uint64_t ref, uint64_t offset)
{
    ((HttpSeek *)(uintptr_t)ref)->s->off = offset;
    return true;
}

bool ff_vive_http_relocated(uint64_t ref, uint64_t *changed)
{
    HTTPContext *s = ((HttpSeek *)(uintptr_t)ref)->s;
    *changed = strcmp(s->uri, s->location) != 0;
    return true;
}

bool ff_vive_http_restore_uri(uint64_t ref)
{
    HTTPContext *s = ((HttpSeek *)(uintptr_t)ref)->s;
    char *restored = av_strdup(s->uri);
    if (!restored) return false;
    av_free(s->location);
    s->location = restored;
    return true;
}

bool ff_vive_http_save_buffer(uint64_t ref, uint64_t *count)
{
    HttpSeek *io = (HttpSeek *)(uintptr_t)ref;
    *count = io->saved = io->s->buf_end - io->s->buf_ptr;
    memcpy(io->bytes, io->s->buf_ptr, io->saved);
    return true;
}

bool ff_vive_http_short_seek(uint64_t ref, uint64_t *limit)
{
    *limit = ffurl_get_short_seek(((HttpSeek *)(uintptr_t)ref)->h);
    return true;
}

bool ff_vive_http_seek_drain(uint64_t ref, uint64_t count, uint64_t *status)
{
    uint8_t discard[4096];
    *status = ffurl_read(((HttpSeek *)(uintptr_t)ref)->s->hd, discard, count);
    return true;
}

bool ff_vive_http_drain_notice(uint64_t ref, uint64_t offset, uint64_t count)
{
    av_log(((HttpSeek *)(uintptr_t)ref)->h, AV_LOG_DEBUG, "Soft-seeking to offset %"PRIu64" by draining "
           "%"PRIu64" remaining byte(s)\n", offset, count);
    return true;
}

bool ff_vive_http_seek_close(uint64_t ref)
{
    ffurl_closep(&((HttpSeek *)(uintptr_t)ref)->s->hd);
    return true;
}

bool ff_vive_http_detach(uint64_t ref)
{
    HttpSeek *io = (HttpSeek *)(uintptr_t)ref;
    io->old = io->s->hd;
    io->s->hd = NULL;
    return true;
}

bool ff_vive_http_seek_reopen(uint64_t ref, uint64_t *status)
{
    AVDictionary *options = NULL;
    *status = http_open_cnx(((HttpSeek *)(uintptr_t)ref)->h, &options);
    av_dict_free(&options);
    return true;
}

bool ff_vive_http_rollback(uint64_t ref, uint64_t offset)
{
    HttpSeek *io = (HttpSeek *)(uintptr_t)ref;
    memcpy(io->s->buffer, io->bytes, io->saved);
    io->s->buf_ptr = io->s->buffer;
    io->s->buf_end = io->s->buffer + io->saved;
    io->s->hd = io->old;
    io->s->off = offset;
    return true;
}

bool ff_vive_http_retire(uint64_t ref)
{
    ffurl_close(((HttpSeek *)(uintptr_t)ref)->old);
    return true;
}

static int64_t http_seek_internal(URLContext *h, int64_t offset, int whence, int force)
{
    HttpSeek io = { .h = h, .s = h->priv_data };
    HTTPContext *s = io.s;
    uint64_t result;
    return vive_url_http_seek((uintptr_t)&io, offset, whence, force, s->off, s->filesize, s->end_off,
                              h->is_streamed, s->hd != NULL, s->willclose,
                              s->range_end, AVERROR(EINVAL), AVERROR(ENOSYS), AVERROR(ENOMEM), &result)
           ? (int64_t)result : AVERROR_BUG;
}
