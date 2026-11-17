/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_udp_resolve_remote(uint64_t ref, uint64_t *length)
{
    UdpEndpoint *job = (UdpEndpoint *)(uintptr_t)ref;
    UDPContext *s = job->io.s;
    char hostname[256];
    int port;
    av_url_split(NULL, 0, NULL, 0, hostname, sizeof(hostname), &port, NULL, 0, job->uri);
    *length = s->dest_addr_len = udp_set_url(job->io.h, &s->dest_addr, hostname, port);
    return true;
}

bool ff_vive_udp_copy_remote(uint64_t ref, uint64_t size)
{
    UdpEndpoint *job = (UdpEndpoint *)(uintptr_t)ref;
    job->io.s->dest_addr_len = size;
    memcpy(&job->io.s->dest_addr, job->address, size);
    return true;
}

bool ff_vive_udp_classify(uint64_t ref)
{
    UDPContext *s = ((UdpIO *)(uintptr_t)ref)->s;
    s->is_multicast = ff_is_multicast_address((struct sockaddr *)&s->dest_addr);
    return true;
}

bool ff_vive_udp_remote_mode(uint64_t ref, uint64_t mode, uint64_t *previous)
{
    UDPContext *s = ((UdpIO *)(uintptr_t)ref)->s;
    *previous = s->is_connected;
    s->is_connected = (int)mode;
    return true;
}

bool ff_vive_udp_connect_tag(uint64_t ref, uint64_t at, uint8_t *dst, size_t size, uint64_t *found)
{
    UdpEndpoint *job = (UdpEndpoint *)(uintptr_t)ref;
    *found = av_find_info_tag((char *)dst, size, "connect", job->uri + at);
    return true;
}

bool ff_vive_udp_connect_remote(uint64_t ref, uint64_t *status)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    *status = connect(io->fd, (struct sockaddr *)&io->s->dest_addr, io->s->dest_addr_len) < 0 ? ff_neterrno() : 0;
    return true;
}

bool ff_vive_udp_connect_error(uint64_t ref)
{
    ff_log_net_error(((UdpIO *)(uintptr_t)ref)->h, AV_LOG_ERROR, "connect");
    return true;
}

int ff_udp_set_remote_url(URLContext *h, const char *uri)
{
    UDPContext *s = h->priv_data;
    UdpEndpoint job = { .io = { .h = h, .s = s, .fd = s->udp_fd }, .uri = uri };
    uint8_t tag[10];
    uint64_t status;
    return vive_url_udp_remote_url((uintptr_t)&job, (const uint8_t *)uri, strlen(uri), tag, sizeof(tag),
                                   AVERROR(EIO), &status) ? (int)status : AVERROR_BUG;
}

int ff_udp_set_remote_addr(URLContext *h, const struct sockaddr *address, socklen_t length, int do_connect)
{
    UDPContext *s = h->priv_data;
    UdpEndpoint job = { .io = { .h = h, .s = s, .fd = s->udp_fd }, .address = address };
    uint64_t status;
    return vive_url_udp_remote_addr((uintptr_t)&job, (size_t)length, sizeof(s->dest_addr), do_connect,
                                    AVERROR(EIO), &status) ? (int)status : AVERROR_BUG;
}
