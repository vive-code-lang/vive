/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_async.h>

typedef struct AsyncIO {
    URLContext *h;
    AsyncContext *c;
    const char *uri;
    int flags;
    AVDictionary **options;
    uint8_t *dst;
} AsyncIO;

static int async_check_interrupt(void *opaque);
static void *async_buffer_task(void *opaque);

bool ff_vive_async_abort_state(uint64_t ref, uint64_t *value)
{
    AsyncIO *io = (AsyncIO *)(uintptr_t)ref;
    *value = atomic_load_explicit(&io->c->abort_request, memory_order_relaxed);
    return true;
}

bool ff_vive_async_abort(uint64_t ref)
{
    AsyncIO *io = (AsyncIO *)(uintptr_t)ref;
    atomic_store_explicit(&io->c->abort_request, 1, memory_order_relaxed);
    return true;
}

bool ff_vive_async_external_interrupt(uint64_t ref, uint64_t *value)
{
    *value = ff_check_interrupt(&((AsyncIO *)(uintptr_t)ref)->c->interrupt_callback);
    return true;
}

bool ff_vive_async_mutex(uint64_t ref, uint64_t lock)
{
    AsyncContext *c = ((AsyncIO *)(uintptr_t)ref)->c;
    if (lock) pthread_mutex_lock(&c->mutex);
    else pthread_mutex_unlock(&c->mutex);
    return true;
}

bool ff_vive_async_signal(uint64_t ref, uint64_t background)
{
    AsyncContext *c = ((AsyncIO *)(uintptr_t)ref)->c;
    pthread_cond_signal(background ? &c->cond_wakeup_background : &c->cond_wakeup_main);
    return true;
}

bool ff_vive_async_wait(uint64_t ref, uint64_t background)
{
    AsyncContext *c = ((AsyncIO *)(uintptr_t)ref)->c;
    pthread_cond_wait(background ? &c->cond_wakeup_background : &c->cond_wakeup_main, &c->mutex);
    return true;
}

bool ff_vive_async_child_read(uint64_t ref, uint8_t *target, size_t size, uint64_t *actual)
{
    *actual = ffurl_read(((AsyncIO *)(uintptr_t)ref)->c->inner, target, size);
    return true;
}

bool ff_vive_async_child_error(uint64_t ref, uint64_t status)
{
    ((AsyncIO *)(uintptr_t)ref)->c->inner_io_error = (int)status;
    return true;
}

bool ff_vive_async_last_child_error(uint64_t ref, uint64_t *status)
{
    *status = ((AsyncIO *)(uintptr_t)ref)->c->inner_io_error;
    return true;
}

bool ff_vive_async_child_seek(uint64_t ref, uint64_t pos, uint64_t whence, uint64_t *status)
{
    *status = ffurl_seek(((AsyncIO *)(uintptr_t)ref)->c->inner, (int64_t)pos, whence);
    return true;
}

bool ff_vive_async_set_eof(uint64_t ref, uint64_t eof)
{
    ((AsyncIO *)(uintptr_t)ref)->c->io_eof_reached = eof;
    return true;
}

bool ff_vive_async_set_error(uint64_t ref, uint64_t error)
{
    ((AsyncIO *)(uintptr_t)ref)->c->io_error = (int)error;
    return true;
}

bool ff_vive_async_worker_state(uint64_t ref, uint64_t *seeking, uint64_t *pos, uint64_t *whence, uint64_t *ended)
{
    AsyncContext *c = ((AsyncIO *)(uintptr_t)ref)->c;
    *seeking = c->seek_request;
    *pos = c->seek_pos;
    *whence = c->seek_whence;
    *ended = c->io_eof_reached;
    return true;
}

bool ff_vive_async_complete_seek(uint64_t ref, uint64_t status)
{
    AsyncContext *c = ((AsyncIO *)(uintptr_t)ref)->c;
    c->seek_ret = (int64_t)status;
    c->seek_completed = 1;
    c->seek_request = 0;
    return true;
}

bool ff_vive_async_reset_ring(uint64_t ref)
{
    RingBuffer *r = &((AsyncIO *)(uintptr_t)ref)->c->ring;
    av_fifo_reset2(r->fifo);
    r->read_pos = 0;
    return true;
}

bool ff_vive_async_free_space(uint64_t ref, uint64_t *size)
{
    *size = av_fifo_can_write(((AsyncIO *)(uintptr_t)ref)->c->ring.fifo);
    return true;
}

static int async_fifo_pull(void *opaque, void *data, size_t *size)
{
    uint64_t status, count;
    if (!vive_url_async_pull((uintptr_t)opaque, data, *size, &status, &count)) return AVERROR_BUG;
    *size = count;
    return (int)status;
}

bool ff_vive_async_fill(uint64_t ref, uint64_t requested, uint64_t *status)
{
    AsyncIO *io = (AsyncIO *)(uintptr_t)ref;
    size_t count = requested;
    int result = av_fifo_write_from_cb(io->c->ring.fifo, async_fifo_pull, io, &count);
    *status = result < 0 ? (int64_t)result : (int64_t)count;
    return true;
}

bool ff_vive_async_snapshot(uint64_t ref, uint64_t *used, uint64_t *cursor, uint64_t *history, uint64_t *eof,
                            uint64_t *error, uint64_t *logical, uint64_t *extent)
{
    AsyncContext *c = ((AsyncIO *)(uintptr_t)ref)->c;
    *used = av_fifo_can_read(c->ring.fifo);
    *cursor = c->ring.read_pos;
    *history = c->ring.read_back_capacity;
    *eof = c->io_eof_reached;
    *error = c->io_error;
    *logical = c->logical_pos;
    *extent = c->logical_size;
    return true;
}

bool ff_vive_async_peek(uint64_t ref, uint64_t at, uint64_t count, uint64_t cursor)
{
    AsyncIO *io = (AsyncIO *)(uintptr_t)ref;
    av_fifo_peek(io->c->ring.fifo, io->dst + at, count, cursor);
    return true;
}

bool ff_vive_async_drain(uint64_t ref, uint64_t count)
{
    av_fifo_drain2(((AsyncIO *)(uintptr_t)ref)->c->ring.fifo, count);
    return true;
}

bool ff_vive_async_ring_cursor(uint64_t ref, uint64_t cursor)
{
    ((AsyncIO *)(uintptr_t)ref)->c->ring.read_pos = cursor;
    return true;
}

bool ff_vive_async_logical(uint64_t ref, uint64_t pos)
{
    ((AsyncIO *)(uintptr_t)ref)->c->logical_pos = (int64_t)pos;
    return true;
}

bool ff_vive_async_position(uint64_t ref, uint64_t *pos)
{
    *pos = ((AsyncIO *)(uintptr_t)ref)->c->logical_pos;
    return true;
}

bool ff_vive_async_seek_request(uint64_t ref, uint64_t pos)
{
    AsyncContext *c = ((AsyncIO *)(uintptr_t)ref)->c;
    c->seek_request = 1;
    c->seek_pos = (int64_t)pos;
    c->seek_whence = SEEK_SET;
    c->seek_completed = 0;
    c->seek_ret = 0;
    return true;
}

bool ff_vive_async_seek_state(uint64_t ref, uint64_t *complete, uint64_t *result)
{
    AsyncContext *c = ((AsyncIO *)(uintptr_t)ref)->c;
    *complete = c->seek_completed;
    *result = c->seek_ret;
    return true;
}

bool ff_vive_async_trace(uint64_t ref, uint64_t kind, uint64_t pos, uint64_t here, uint64_t amount)
{
    AsyncIO *io = (AsyncIO *)(uintptr_t)ref;
    if (!kind) av_log(io->h, AV_LOG_TRACE, "async_seek: AVSEEK_SIZE: %"PRId64"\n", (int64_t)pos);
    else if (kind == 1) av_log(io->h, AV_LOG_TRACE, "async_seek: %"PRId64"\n", (int64_t)pos);
    else av_log(io->h, AV_LOG_TRACE, "async_seek: fask_seek %"PRId64" from %d dist:%d/%d\n",
                (int64_t)pos, (int)here, (int)(pos - here), (int)amount);
    return true;
}

bool ff_vive_async_ring_alloc(uint64_t ref, uint64_t capacity, uint64_t history)
{
    RingBuffer *r = &((AsyncIO *)(uintptr_t)ref)->c->ring;
    *r = (RingBuffer){ .fifo = av_fifo_alloc2(capacity, 1, 0), .read_back_capacity = history };
    return r->fifo != NULL;
}

bool ff_vive_async_ring_free(uint64_t ref)
{
    av_fifo_freep2(&((AsyncIO *)(uintptr_t)ref)->c->ring.fifo);
    return true;
}

bool ff_vive_async_open_child(uint64_t ref, uint64_t skip, uint64_t *status)
{
    AsyncIO *io = (AsyncIO *)(uintptr_t)ref;
    URLContext *h = io->h;
    AVIOInterruptCB interrupt = { .callback = async_check_interrupt, .opaque = h };
    io->c->interrupt_callback = h->interrupt_callback;
    *status = ffurl_open_whitelist(&io->c->inner, io->uri + skip, io->flags, &interrupt, io->options,
                                   h->protocol_whitelist, h->protocol_blacklist, h);
    return true;
}

bool ff_vive_async_close_child(uint64_t ref)
{
    ffurl_closep(&((AsyncIO *)(uintptr_t)ref)->c->inner);
    return true;
}

bool ff_vive_async_child_info(uint64_t ref)
{
    AsyncIO *io = (AsyncIO *)(uintptr_t)ref;
    io->c->logical_size = ffurl_size(io->c->inner);
    io->h->is_streamed = io->c->inner->is_streamed;
    return true;
}

bool ff_vive_async_initialize(uint64_t ref, uint64_t stage, uint64_t *status)
{
    AsyncIO *io = (AsyncIO *)(uintptr_t)ref;
    AsyncContext *c = io->c;
    int ret;
    if (!stage) ret = pthread_mutex_init(&c->mutex, NULL);
    else if (stage == 1) ret = pthread_cond_init(&c->cond_wakeup_main, NULL);
    else if (stage == 2) ret = pthread_cond_init(&c->cond_wakeup_background, NULL);
    else ret = pthread_create(&c->async_buffer_thread, NULL, async_buffer_task, io->h);
    *status = AVERROR(ret);
    return true;
}

bool ff_vive_async_destroy(uint64_t ref, uint64_t stage)
{
    AsyncContext *c = ((AsyncIO *)(uintptr_t)ref)->c;
    if (!stage) pthread_mutex_destroy(&c->mutex);
    else pthread_cond_destroy(stage == 1 ? &c->cond_wakeup_main : &c->cond_wakeup_background);
    return true;
}

bool ff_vive_async_join(uint64_t ref, uint64_t *status)
{
    *status = pthread_join(((AsyncIO *)(uintptr_t)ref)->c->async_buffer_thread, NULL);
    return true;
}

bool ff_vive_async_report(uint64_t ref, uint64_t event, uint64_t code, uint64_t skip)
{
    AsyncIO *io = (AsyncIO *)(uintptr_t)ref;
    static const char *const events[] = { "pthread_mutex_init failed", "pthread_cond_init failed",
                                         "pthread_cond_init failed", "pthread_create failed" };
    if (event < 4) av_log(io->h, AV_LOG_ERROR, "%s : %s\n", events[event], av_err2str((int)code));
    else if (event == 4) av_log(io->h, AV_LOG_ERROR, "ffurl_open failed : %s, %s\n", av_err2str((int)code), io->uri + skip);
    else av_log(io->h, AV_LOG_ERROR, "pthread_join(): %s\n", av_err2str((int)code));
    return true;
}

static int async_check_interrupt(void *opaque)
{
    URLContext *h = opaque;
    AsyncIO io = { .h = h, .c = h->priv_data };
    uint64_t stop;
    return vive_url_async_interrupted((uintptr_t)&io, &stop) ? (int)stop : 1;
}

static void *async_buffer_task(void *opaque)
{
    URLContext *h = opaque;
    AsyncIO io = { .h = h, .c = h->priv_data };
    ff_thread_setname("async");
    av_assert0(vive_url_async_worker((uintptr_t)&io, AVERROR_EXIT));
    return NULL;
}

static int async_open(URLContext *h, const char *uri, int flags, AVDictionary **options)
{
    AsyncIO io = { .h = h, .c = h->priv_data, .uri = uri, .flags = flags, .options = options };
    uint64_t status;
    atomic_init(&io.c->abort_request, 0);
    return vive_url_async_open((uintptr_t)&io, (const uint8_t *)uri, strlen(uri), AVERROR(ENOMEM), &status)
           ? (int)status : AVERROR_BUG;
}

static int async_read(URLContext *h, unsigned char *buf, int size)
{
    AsyncIO io = { .h = h, .c = h->priv_data, .dst = buf };
    uint64_t status;
    return vive_url_async_read((uintptr_t)&io, size, buf != NULL, AVERROR_EOF, AVERROR_EXIT, &status)
           ? (int)status : AVERROR_BUG;
}

static int64_t async_seek(URLContext *h, int64_t pos, int whence)
{
    AsyncIO io = { .h = h, .c = h->priv_data };
    uint64_t status;
    return vive_url_async_seek((uintptr_t)&io, pos, whence, AVERROR(EINVAL), AVERROR_EOF, AVERROR_EXIT, &status)
           ? (int64_t)status : AVERROR_BUG;
}

static int async_close(URLContext *h)
{
    AsyncIO io = { .h = h, .c = h->priv_data };
    return vive_url_async_close((uintptr_t)&io) ? 0 : AVERROR_BUG;
}
