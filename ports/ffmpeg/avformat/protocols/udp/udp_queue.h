/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_udp_lock(uint64_t ref)
{
#if HAVE_PTHREAD_CANCEL
    pthread_mutex_lock(&((UdpIO *)(uintptr_t)ref)->s->mutex);
#endif
    return true;
}

bool ff_vive_udp_unlock(uint64_t ref)
{
#if HAVE_PTHREAD_CANCEL
    pthread_mutex_unlock(&((UdpIO *)(uintptr_t)ref)->s->mutex);
#endif
    return true;
}

bool ff_vive_udp_signal(uint64_t ref)
{
#if HAVE_PTHREAD_CANCEL
    pthread_cond_signal(&((UdpIO *)(uintptr_t)ref)->s->cond);
#endif
    return true;
}

bool ff_vive_udp_wait_ready(uint64_t ref, uint64_t usec, uint64_t *status)
{
#if HAVE_PTHREAD_CANCEL
    UDPContext *s = ((UdpIO *)(uintptr_t)ref)->s;
    int err;
    if (usec) {
        int64_t t = av_gettime() + usec;
        struct timespec until = { .tv_sec = t / 1000000, .tv_nsec = (t % 1000000) * 1000 };
        err = pthread_cond_timedwait(&s->cond, &s->mutex, &until);
    } else {
        err = pthread_cond_wait(&s->cond, &s->mutex);
    }
    *status = AVERROR(err == ETIMEDOUT ? EAGAIN : err);
#else
    *status = AVERROR(ENOSYS);
#endif
    return true;
}

bool ff_vive_udp_queue_state(uint64_t ref, uint64_t writing, uint64_t *available, uint64_t *error, uint64_t *closing)
{
    UDPContext *s = ((UdpIO *)(uintptr_t)ref)->s;
    *available = av_fifo_can_read(writing ? s->tx_fifo : s->rx_fifo);
    *error = s->circular_buffer_error;
    *closing = s->close_req;
    return true;
}

bool ff_vive_udp_queue_room(uint64_t ref, uint64_t writing, uint64_t *size)
{
    UDPContext *s = ((UdpIO *)(uintptr_t)ref)->s;
    *size = av_fifo_can_write(writing ? s->tx_fifo : s->rx_fifo);
    return true;
}

bool ff_vive_udp_queue_error(uint64_t ref, uint64_t error)
{
    ((UdpIO *)(uintptr_t)ref)->s->circular_buffer_error = (int)error;
    return true;
}

bool ff_vive_udp_next(uint64_t ref, uint64_t writing, uint64_t *size)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    UDPContext *s = io->s;
    if (writing) {
        uint8_t prefix[4];
        av_fifo_read(s->tx_fifo, prefix, sizeof(prefix));
        *size = AV_RL32(prefix);
        av_assert0(*size <= sizeof(s->tmp));
        av_fifo_read(s->tx_fifo, s->tmp, *size);
    } else {
        av_fifo_read(s->rx_fifo, &io->packet, sizeof(io->packet));
        s->last_recv_addr = io->packet.addr;
        s->last_recv_addr_len = io->packet.addr_len;
        *size = io->packet.pkt_size;
    }
    return true;
}

bool ff_vive_udp_deliver(uint64_t ref, uint64_t count, uint64_t skip)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    av_fifo_read(io->s->rx_fifo, io->dst, count);
    av_fifo_drain2(io->s->rx_fifo, skip);
    return true;
}

bool ff_vive_udp_enqueue(uint64_t ref, uint64_t writing, uint64_t size)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    UDPContext *s = io->s;
    if (writing) {
        uint8_t prefix[4];
        AV_WL32(prefix, size);
        av_fifo_write(s->tx_fifo, prefix, sizeof(prefix));
        av_fifo_write(s->tx_fifo, io->src, size);
    } else {
        io->packet.pkt_size = size;
        memcpy(s->tmp, &io->packet, sizeof(io->packet));
        av_fifo_write(s->rx_fifo, s->tmp, size + sizeof(io->packet));
    }
    return true;
}

bool ff_vive_udp_wait_socket(uint64_t ref, uint64_t writing, uint64_t *status)
{
    *status = ff_network_wait_fd(((UdpIO *)(uintptr_t)ref)->fd, writing);
    return true;
}

bool ff_vive_udp_receive(uint64_t ref, uint64_t worker, uint64_t *status)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    struct sockaddr_storage *sender = worker ? &io->packet.addr : &io->s->last_recv_addr;
    socklen_t *length = worker ? &io->packet.addr_len : &io->s->last_recv_addr_len;
    *length = sizeof(*sender);
    int ret = recvfrom(io->fd, io->dst, io->size, 0, (struct sockaddr *)sender, length);
    *status = ret < 0 ? ff_neterrno() : ret;
    return true;
}

bool ff_vive_udp_filtered(uint64_t ref, uint64_t worker, uint64_t *rejected)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    *rejected = ff_ip_check_source_lists(worker ? &io->packet.addr : &io->s->last_recv_addr, &io->s->filters);
    return true;
}

bool ff_vive_udp_connected(uint64_t ref, uint64_t *peer)
{
    *peer = ((UdpIO *)(uintptr_t)ref)->s->is_connected;
    return true;
}

bool ff_vive_udp_send(uint64_t ref, uint64_t peer, uint64_t at, uint64_t size, uint64_t *status)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    const uint8_t *src = io->src + at;
    int ret = peer ? send(io->fd, src, size, 0)
                   : sendto(io->fd, src, size, 0, (struct sockaddr *)&io->s->dest_addr, io->s->dest_addr_len);
    *status = ret < 0 ? ff_neterrno() : ret;
    return true;
}

bool ff_vive_udp_io_notice(uint64_t ref, uint64_t kind)
{
    static const struct { int level; const char *text; } messages[] = {
        { AV_LOG_WARNING, "Part of datagram lost due to insufficient buffer size\n" },
        { AV_LOG_ERROR, "Failed to set blocking mode" },
        { AV_LOG_WARNING, "Circular buffer overrun. Surviving due to overrun_nonfatal option\n" },
        { AV_LOG_ERROR, "Circular buffer overrun. To avoid, increase fifo_size URL option. To survive in such case, use overrun_nonfatal option\n" }
    };
    av_log(((UdpIO *)(uintptr_t)ref)->h, messages[kind].level, "%s", messages[kind].text);
    return true;
}

bool ff_vive_udp_blocking(uint64_t ref, uint64_t *status)
{
    *status = ff_socket_nonblock(((UdpIO *)(uintptr_t)ref)->fd, 0);
    return true;
}

bool ff_vive_udp_cancellable(uint64_t enabled)
{
#if HAVE_PTHREAD_CANCEL
    int previous;
    pthread_setcancelstate(enabled ? PTHREAD_CANCEL_ENABLE : PTHREAD_CANCEL_DISABLE, &previous);
#endif
    return true;
}

bool ff_vive_udp_clock(uint64_t *stamp)
{
    *stamp = av_gettime_relative();
    return true;
}

bool ff_vive_udp_sleep(uint64_t usec)
{
    av_usleep(usec);
    return true;
}

static int udp_read(URLContext *h, uint8_t *buf, int size)
{
    UDPContext *s = h->priv_data;
    UdpIO io = { .h = h, .s = s, .fd = s->udp_fd, .size = size, .dst = buf };
    uint64_t status;
    return vive_url_udp_read((uintptr_t)&io, size, s->rx_fifo != NULL, h->flags & AVIO_FLAG_NONBLOCK,
                             AVERROR(EAGAIN), AVERROR(EINTR), &status) ? (int)status : AVERROR_BUG;
}

static int udp_write(URLContext *h, const uint8_t *buf, int size)
{
    UDPContext *s = h->priv_data;
    UdpIO io = { .h = h, .s = s, .fd = s->udp_fd, .size = size, .src = buf };
    uint64_t status;
    return vive_url_udp_write((uintptr_t)&io, size, s->tx_fifo != NULL, h->flags & AVIO_FLAG_NONBLOCK,
                              AVERROR(ENOMEM), &status) ? (int)status : AVERROR_BUG;
}

#if HAVE_PTHREAD_CANCEL
static void *circular_buffer_task_rx(void *opaque)
{
    URLContext *h = opaque;
    UDPContext *s = h->priv_data;
    UdpIO io = { .h = h, .s = s, .fd = s->udp_fd, .dst = s->tmp + sizeof(io.packet),
                 .size = sizeof(s->tmp) - sizeof(io.packet) };
    ff_thread_setname("udp-rx");
    vive_url_udp_rx_task((uintptr_t)&io, sizeof(io.packet), s->overrun_nonfatal, AVERROR(EAGAIN),
                         AVERROR(EINTR), AVERROR(EIO));
    return NULL;
}

static void *circular_buffer_task_tx(void *opaque)
{
    URLContext *h = opaque;
    UDPContext *s = h->priv_data;
    UdpIO io = { .h = h, .s = s, .fd = s->udp_fd, .src = s->tmp };
    ff_thread_setname("udp-tx");
    vive_url_udp_tx_task((uintptr_t)&io, s->bitrate, s->burst_bits, h->max_packet_size,
                         AVERROR(EAGAIN), AVERROR(EINTR), AVERROR(EIO));
    return NULL;
}
#endif
