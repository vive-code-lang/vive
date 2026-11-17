/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

bool ff_vive_http_body_read(uint64_t ref, uint8_t *dst, size_t size, uint64_t *status)
{
    *status = http_buf_read((URLContext *)(uintptr_t)ref, dst, size);
    return true;
}

bool ff_vive_http_inflate_state(uint64_t ref, uint64_t *allocated, uint64_t *available)
{
#if CONFIG_ZLIB
    HTTPContext *s = ((URLContext *)(uintptr_t)ref)->priv_data;
    *allocated = s->inflate_buffer != NULL; *available = s->inflate_stream.avail_in;
#else
    *allocated = *available = 0;
#endif
    return true;
}
bool ff_vive_http_inflate_buffer(uint64_t ref, uint64_t *status)
{
#if CONFIG_ZLIB
    HTTPContext *s = ((URLContext *)(uintptr_t)ref)->priv_data;
    *status = (s->inflate_buffer = av_malloc(DECOMPRESS_BUF_SIZE)) ? 0 : AVERROR(ENOMEM);
#else
    *status = AVERROR(ENOSYS);
#endif
    return true;
}
bool ff_vive_http_inflate_refill(uint64_t ref, uint64_t *count)
{
#if CONFIG_ZLIB
    URLContext *h = (URLContext *)(uintptr_t)ref;
    HTTPContext *s = h->priv_data;
    *count = http_buf_read(h, s->inflate_buffer, DECOMPRESS_BUF_SIZE);
#else
    *count = AVERROR(ENOSYS);
#endif
    return true;
}
bool ff_vive_http_inflate_supply(uint64_t ref, uint64_t count)
{
#if CONFIG_ZLIB
    HTTPContext *s = ((URLContext *)(uintptr_t)ref)->priv_data;
    s->inflate_stream.next_in = s->inflate_buffer;
    s->inflate_stream.avail_in = count;
#endif
    return true;
}
bool ff_vive_http_inflate_chunk(uint64_t ref, uint8_t *dst, size_t size, uint64_t *status, uint64_t *remaining)
{
#if CONFIG_ZLIB
    HTTPContext *s = ((URLContext *)(uintptr_t)ref)->priv_data;
    s->inflate_stream.next_out = dst;
    s->inflate_stream.avail_out = size;
    *status = inflate(&s->inflate_stream, Z_SYNC_FLUSH);
    *remaining = s->inflate_stream.avail_out;
#else
    *status = AVERROR(ENOSYS); *remaining = size;
#endif
    return true;
}
bool ff_vive_http_inflate_notice(uint64_t ref, uint64_t status)
{
#if CONFIG_ZLIB
    URLContext *h = (URLContext *)(uintptr_t)ref;
    HTTPContext *s = h->priv_data;
    av_log(h, AV_LOG_WARNING, "inflate return value: %d, %s\n", (int)status, s->inflate_stream.msg);
#endif
    return true;
}

bool ff_vive_http_headers(uint64_t ref, uint64_t *status)
{
    *status = http_read_header((URLContext *)(uintptr_t)ref);
    return true;
}

bool ff_vive_http_stream_state(uint64_t ref, uint64_t *streamed, uint64_t *off, uint64_t *size, uint64_t *close)
{
    URLContext *h = (URLContext *)(uintptr_t)ref;
    HTTPContext *s = h->priv_data;
    *streamed = h->is_streamed; *off = s->off; *size = s->filesize; *close = s->willclose;
    return true;
}

bool ff_vive_http_stream_close(uint64_t ref)
{
    HTTPContext *s = ((URLContext *)(uintptr_t)ref)->priv_data;
    ffurl_closep(&s->hd);
    return true;
}

bool ff_vive_http_continue_range(uint64_t ref, uint64_t *status)
{
    URLContext *h = (URLContext *)(uintptr_t)ref;
    HTTPContext *s = h->priv_data;
    AVDictionary *options = NULL;
    s->initial_requests = 0;
    *status = http_open_cnx(h, &options);
    av_dict_free(&options);
    return true;
}

bool ff_vive_http_read_retry_notice(uint64_t ref, uint64_t off, uint64_t delay, uint64_t error)
{
    av_log((void *)(uintptr_t)ref, AV_LOG_WARNING, "Will reconnect at %"PRIu64" in %d second(s), error=%s.\n",
           off, (int)delay, av_err2str((int)error));
    return true;
}

bool ff_vive_http_sleep(uint64_t ref, uint64_t us, uint64_t *status)
{
    URLContext *h = (URLContext *)(uintptr_t)ref;
    *status = ff_network_sleep_interruptible(us, &h->interrupt_callback);
    return true;
}

bool ff_vive_http_seek_again(uint64_t ref, uint64_t off, uint64_t *status)
{
    *status = http_seek_internal((URLContext *)(uintptr_t)ref, off, SEEK_SET, 1);
    return true;
}

bool ff_vive_http_wrong_offset(uint64_t ref, uint64_t offset)
{
    av_log((void *)(uintptr_t)ref, AV_LOG_ERROR, "Failed to reconnect at %"PRIu64".\n", offset);
    return true;
}

static int http_read_stream(URLContext *h, uint8_t *buf, int size)
{
    HTTPContext *s = h->priv_data;
    uint64_t status;
#if CONFIG_ZLIB
    int compressed = s->compressed;
#else
    int compressed = 0;
#endif
    return vive_url_http_stream((uintptr_t)h, buf, size, s->hd != NULL, s->end_chunked_post, s->end_header,
                                compressed, s->reconnect, s->reconnect_at_eof, s->reconnect_streamed,
                                s->reconnect_delay_max, s->reconnect_max_retries, s->reconnect_delay_total_max,
                                AVERROR_EOF, AVERROR_EXIT, AVERROR(EAGAIN), AVERROR(EIO), AVERROR(ETIMEDOUT),
                                &status) ? (int)status : AVERROR_BUG;
}

bool ff_vive_http_stream_read(uint64_t ref, uint8_t *dst, size_t size, uint64_t *status)
{
    *status = http_read_stream((URLContext *)(uintptr_t)ref, dst, size);
    return true;
}

bool ff_vive_http_metadata_packet(uint64_t ref, const uint8_t *value, size_t n, uint64_t *status)
{
    HTTPContext *s = ((URLContext *)(uintptr_t)ref)->priv_data;
    *status = av_opt_set(s, "icy_metadata_packet", (const char *)value, 0);
    return true;
}

bool ff_vive_http_icy_count(uint64_t ref, uint64_t value)
{
    ((HTTPContext *)((URLContext *)(uintptr_t)ref)->priv_data)->icy_data_read = value;
    return true;
}

bool ff_vive_http_metadata_entry(uint64_t ref, const uint8_t *key, size_t kn, const uint8_t *value, size_t vn)
{
    URLContext *h = (URLContext *)(uintptr_t)ref;
    HTTPContext *s = h->priv_data;
    av_dict_set(&s->metadata, (const char *)key, (const char *)value, 0);
    av_log(h, AV_LOG_VERBOSE, "Metadata update for %s: %s\n", key, value);
    return true;
}

static int http_read(URLContext *h, uint8_t *buf, int size)
{
    HTTPContext *s = h->priv_data;
    uint8_t metadata[255 * 16 + 1];
    uint64_t status, count;
    if (!vive_url_http_read((uintptr_t)h, buf, size, metadata, sizeof(metadata), s->icy_metaint,
                            s->icy_data_read, AVERROR_INVALIDDATA, &status, &count)) return AVERROR_BUG;
    s->icy_data_read = count;
    return (int)status;
}
