/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_udp_queue_alloc(uint64_t ref, uint64_t output, uint64_t bytes, uint64_t *status)
{
    UDPContext *s = ((UdpIO *)(uintptr_t)ref)->s;
    AVFifo **fifo = output ? &s->tx_fifo : &s->rx_fifo;
    *fifo = av_fifo_alloc2((size_t)bytes, 1, 0);
    *status = *fifo ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_udp_start_mutex(uint64_t ref, uint64_t *status)
{
#if HAVE_PTHREAD_CANCEL
    *status = pthread_mutex_init(&((UdpIO *)(uintptr_t)ref)->s->mutex, NULL);
#else
    *status = ENOSYS;
#endif
    return true;
}

bool ff_vive_udp_start_condition(uint64_t ref, uint64_t *status)
{
#if HAVE_PTHREAD_CANCEL
    *status = pthread_cond_init(&((UdpIO *)(uintptr_t)ref)->s->cond, NULL);
#else
    *status = ENOSYS;
#endif
    return true;
}

bool ff_vive_udp_start_worker(uint64_t ref, uint64_t writing, uint64_t *status)
{
#if HAVE_PTHREAD_CANCEL
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    *status = pthread_create(&io->s->circular_buffer_thread, NULL, writing ? circular_buffer_task_tx : circular_buffer_task_rx, io->h);
#else
    *status = ENOSYS;
#endif
    return true;
}

bool ff_vive_udp_worker_started(uint64_t ref)
{
#if HAVE_PTHREAD_CANCEL
    ((UdpIO *)(uintptr_t)ref)->s->thread_started = 1;
#endif
    return true;
}

bool ff_vive_udp_worker_notice(uint64_t ref, uint64_t kind, uint64_t code)
{
    static const char *const messages[] = { "pthread_mutex_init failed", "pthread_cond_init failed", "pthread_create failed", "pthread_join()" };
    av_log(((UdpIO *)(uintptr_t)ref)->h, AV_LOG_ERROR, "%s: %s\n", messages[kind], strerror((int)code));
    return true;
}

bool ff_vive_udp_end_condition(uint64_t ref)
{
#if HAVE_PTHREAD_CANCEL
    pthread_cond_destroy(&((UdpIO *)(uintptr_t)ref)->s->cond);
#endif
    return true;
}

bool ff_vive_udp_end_mutex(uint64_t ref)
{
#if HAVE_PTHREAD_CANCEL
    pthread_mutex_destroy(&((UdpIO *)(uintptr_t)ref)->s->mutex);
#endif
    return true;
}

bool ff_vive_udp_close_request(uint64_t ref)
{
    ((UdpIO *)(uintptr_t)ref)->s->close_req = 1;
    return true;
}

bool ff_vive_udp_cancel_worker(uint64_t ref)
{
#if HAVE_PTHREAD_CANCEL
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
#ifdef _WIN32
    shutdown(io->fd, SD_RECEIVE);
    CancelIoEx((HANDLE)(SOCKET)io->fd, NULL);
#else
    pthread_cancel(io->s->circular_buffer_thread);
#endif
#endif
    return true;
}

bool ff_vive_udp_join_worker(uint64_t ref, uint64_t *status)
{
#if HAVE_PTHREAD_CANCEL
    *status = pthread_join(((UdpIO *)(uintptr_t)ref)->s->circular_buffer_thread, NULL);
#else
    *status = ENOSYS;
#endif
    return true;
}

bool ff_vive_udp_close_fd(uint64_t ref)
{
    closesocket(((UdpIO *)(uintptr_t)ref)->fd);
    return true;
}

bool ff_vive_udp_release(uint64_t ref)
{
    UDPContext *s = ((UdpIO *)(uintptr_t)ref)->s;
    av_fifo_freep2(&s->rx_fifo);
    av_fifo_freep2(&s->tx_fifo);
    ff_ip_reset_filters(&s->filters);
    return true;
}

static int udp_open_protocol(URLContext *h, const char *uri, int flags, int lite)
{
    UDPContext *s = h->priv_data;
    UdpOpen job = { .io = { .h = h, .s = s, .fd = -1 }, .uri = uri };
    uint64_t status;
    return vive_url_udp_open((uintptr_t)&job, (const uint8_t *)uri, strlen(uri), flags, s->buffer_size, lite,
                             HAVE_PTHREAD_CANCEL, AVERROR(EINVAL), AVERROR(EIO), AVERROR(ENOSYS), &status)
           ? (int)status : AVERROR_BUG;
}

static int udp_open(URLContext *h, const char *uri, int flags) { return udp_open_protocol(h, uri, flags, 0); }
static int udplite_open(URLContext *h, const char *uri, int flags) { return udp_open_protocol(h, uri, flags, 1); }

static int udp_close(URLContext *h)
{
    UDPContext *s = h->priv_data;
    UdpIO job = { .h = h, .s = s, .fd = s->udp_fd };
#if HAVE_PTHREAD_CANCEL
    const int started = s->thread_started;
#else
    const int started = 0;
#endif
    return vive_url_udp_close((uintptr_t)&job, h->flags & AVIO_FLAG_READ, s->is_multicast, started) ? 0 : AVERROR_BUG;
}
