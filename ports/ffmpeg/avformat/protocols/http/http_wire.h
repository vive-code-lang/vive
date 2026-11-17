/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

typedef struct HttpWire {
    URLContext *h;
    HTTPContext *s;
} HttpWire;

bool ff_vive_http_transport_read(uint64_t ref, uint8_t *buf, size_t n, uint64_t *status)
{
    *status = ffurl_read(((HttpWire *)(uintptr_t)ref)->s->hd, buf, n);
    return true;
}

bool ff_vive_http_transport_write(uint64_t ref, const uint8_t *buf, size_t n, uint64_t *status)
{
    *status = ffurl_write(((HttpWire *)(uintptr_t)ref)->s->hd, buf, n);
    return true;
}

bool ff_vive_http_buffered(uint64_t ref, uint64_t *count)
{
    HTTPContext *s = ((HttpWire *)(uintptr_t)ref)->s;
    *count = s->buf_ptr ? s->buf_end - s->buf_ptr : 0;
    return true;
}

bool ff_vive_http_consume(uint64_t ref, uint8_t *dst, size_t size)
{
    HTTPContext *s = ((HttpWire *)(uintptr_t)ref)->s;
    memcpy(dst, s->buf_ptr, size);
    s->buf_ptr += size;
    return true;
}

bool ff_vive_http_disconnect(uint64_t ref)
{
    ffurl_closep(&((HttpWire *)(uintptr_t)ref)->s->hd);
    return true;
}

bool ff_vive_http_nonblocking(uint64_t ref, uint64_t enabled)
{
    URLContext *child = ((HttpWire *)(uintptr_t)ref)->s->hd;
    if (enabled) child->flags |= AVIO_FLAG_NONBLOCK;
    else child->flags &= ~AVIO_FLAG_NONBLOCK;
    return true;
}

bool ff_vive_http_wire_notice(uint64_t ref, uint64_t event, uint64_t a, uint64_t b)
{
    URLContext *h = ((HttpWire *)(uintptr_t)ref)->h;
    switch (event) {
    case 0: av_log(h, AV_LOG_TRACE, "Chunked encoding data size: %"PRIu64"\n", a); break;
    case 1: av_log(h, AV_LOG_DEBUG, "Last chunk received, closing conn\n"); break;
    case 2: av_log(h, AV_LOG_ERROR, "Invalid chunk size %"PRIu64"\n", a); break;
    case 3: av_log(h, AV_LOG_ERROR, "Stream ends prematurely at %"PRIu64", should be %"PRIu64"\n", a, b); break;
    case 4: av_log(h, AV_LOG_ERROR, "URL read error: %s\n", av_err2str((int)a)); break;
    }
    return true;
}

static int http_get_line(HTTPContext *s, char *line, int line_size)
{
    HttpWire io = { NULL, s };
    uint64_t status, pos, stop;
    if (!vive_url_http_line((uintptr_t)&io, s->buffer, sizeof(s->buffer), (uint8_t *)line, line_size,
                            s->buf_ptr ? s->buf_ptr - s->buffer : 0, s->buf_end ? s->buf_end - s->buffer : 0,
                            AVERROR_EOF, &status, &pos, &stop)) return AVERROR_BUG;
    s->buf_ptr = s->buffer + pos;
    s->buf_end = s->buffer + stop;
    return (int)status;
}

bool ff_vive_http_read_line(uint64_t ref, uint8_t *dst, size_t size, uint64_t *status)
{
    *status = http_get_line(((HttpWire *)(uintptr_t)ref)->s, (char *)dst, size);
    return true;
}

static int http_buf_read(URLContext *h, uint8_t *buf, int size)
{
    HttpWire io = {h, h->priv_data};
    HTTPContext *s = io.s;
    uint8_t line[32];
    uint64_t status, offset, chunksize, ended;
    if (!vive_url_http_body((uintptr_t)&io, buf, size, line, sizeof(line), s->hd != NULL,
                            s->chunksize, s->chunkend, s->multiple_requests, s->willclose, s->off,
                            s->end_off, s->filesize, s->range_end, AVERROR_EOF, AVERROR(EINVAL),
                            AVERROR(EAGAIN), AVERROR(EIO), &status, &offset, &chunksize, &ended)) return AVERROR_BUG;
    s->off = offset;
    s->chunksize = chunksize;
    s->chunkend = ended;
    return (int)status;
}

static int http_write(URLContext *h, const uint8_t *buf, int size)
{
    HttpWire io = {h, h->priv_data};
    uint8_t header[11];
    uint64_t status;
    return vive_url_http_write((uintptr_t)&io, buf, size, header, sizeof(header), io.s->chunked_post,
                               &status) ? (int)status : AVERROR_BUG;
}

static int http_shutdown(URLContext *h, int flags)
{
    HttpWire io = {h, h->priv_data};
    uint8_t scratch[1024];
    uint64_t status, ended;
    if (!vive_url_http_shutdown((uintptr_t)&io, scratch, sizeof(scratch), flags, io.s->chunked_post,
                                io.s->listen, io.s->end_chunked_post, AVERROR(EAGAIN), &status, &ended)) return AVERROR_BUG;
    io.s->end_chunked_post = ended;
    return (int)status;
}
