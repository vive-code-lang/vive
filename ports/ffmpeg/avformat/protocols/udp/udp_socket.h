/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_udp_begin(uint64_t ref, uint64_t buffer, uint64_t lite)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    io->h->is_streamed = 1;
    io->s->buffer_size = (int)buffer;
    if (lite) io->s->udplite_coverage = UDP_HEADER_SIZE;
    return true;
}

bool ff_vive_udp_query(uint64_t ref, uint64_t at, uint64_t *status)
{
    UdpOpen *job = (UdpOpen *)(uintptr_t)ref;
    *status = ff_parse_opts_from_query_string(job->io.s, job->uri + at, 1);
    return true;
}

bool ff_vive_udp_input_options(uint64_t ref, uint64_t *overrun, uint64_t *rate, uint64_t *packets,
                               uint64_t *sources, uint64_t *block, uint64_t *packet_size)
{
    UDPContext *s = ((UdpIO *)(uintptr_t)ref)->s;
    *overrun = s->overrun_nonfatal;
    *rate = s->bitrate;
    *packets = s->circular_buffer_size;
    *sources = s->sources != NULL;
    *block = s->block != NULL;
    *packet_size = s->pkt_size;
    return true;
}

bool ff_vive_udp_unavailable(uint64_t ref, uint64_t kind)
{
    URLContext *h = ((UdpIO *)(uintptr_t)ref)->h;
    static const char *const names[] = { "overrun_nonfatal", "bitrate", "fifo_size" };
    if (kind == 3)
        av_log(h, AV_LOG_WARNING, "'bitrate' option was set but 'circular_buffer_size' is not, but required\n");
    else
        av_log(h, AV_LOG_WARNING, "'%s' option was set but it is not supported on this build (pthread support is required)\n", names[kind]);
    return true;
}

bool ff_vive_udp_parse_sources(uint64_t ref, uint64_t include, uint64_t *status)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    *status = include ? ff_ip_parse_sources(io->h, io->s->sources, &io->s->filters)
                      : ff_ip_parse_blocks(io->h, io->s->block, &io->s->filters);
    return true;
}

bool ff_vive_udp_prepare_url(uint64_t ref, uint64_t capacity, uint64_t packet, uint64_t *first, uint64_t *port)
{
    UdpOpen *job = (UdpOpen *)(uintptr_t)ref;
    job->io.s->circular_buffer_size = (int)capacity;
    job->io.h->max_packet_size = (int)packet;
    job->io.h->rw_timeout = job->io.s->timeout;
    av_url_split(NULL, 0, NULL, 0, job->hostname, sizeof(job->hostname), &job->port, NULL, 0, job->uri);
    *first = (uint8_t)job->hostname[0];
    *port = job->port;
    return true;
}

bool ff_vive_udp_set_remote(uint64_t ref, uint64_t *status)
{
    UdpOpen *job = (UdpOpen *)(uintptr_t)ref;
    *status = ff_udp_set_remote_url(job->io.h, job->uri);
    return true;
}

bool ff_vive_udp_bind_options(uint64_t ref, uint64_t *multicast, uint64_t *port, uint64_t *local)
{
    UDPContext *s = ((UdpIO *)(uintptr_t)ref)->s;
    *multicast = s->is_multicast;
    *port = s->local_port;
    *local = s->localaddr && *s->localaddr;
    return true;
}

bool ff_vive_udp_set_port(uint64_t ref, uint64_t port)
{
    ((UdpIO *)(uintptr_t)ref)->s->local_port = (int)port;
    return true;
}

bool ff_vive_udp_resolve_local(uint64_t ref, uint64_t use_hostname, uint64_t *found)
{
    UdpOpen *job = (UdpOpen *)(uintptr_t)ref;
    UDPContext *s = job->io.s;
    const char *host = use_hostname ? job->hostname : s->localaddr;
    int family = s->dest_addr.ss_family ? s->dest_addr.ss_family : AF_UNSPEC;
    job->address = job->addresses = ff_ip_resolve_host(job->io.h, host && *host ? host : NULL,
                                                       s->local_port, SOCK_DGRAM, family, AI_PASSIVE);
    *found = job->addresses != NULL;
    return true;
}

bool ff_vive_udp_create_socket(uint64_t ref, uint64_t *fd)
{
    UdpOpen *job = (UdpOpen *)(uintptr_t)ref;
    *fd = job->io.fd = ff_socket(job->address->ai_family, SOCK_DGRAM, job->io.s->udplite_coverage ? IPPROTO_UDPLITE : 0, job->io.h);
    return true;
}

bool ff_vive_udp_next_address(uint64_t ref, uint64_t *found)
{
    UdpOpen *job = (UdpOpen *)(uintptr_t)ref;
    job->address = job->address->ai_next;
    *found = job->address != NULL;
    return true;
}

bool ff_vive_udp_addresses_done(uint64_t ref, uint64_t selected)
{
    UdpOpen *job = (UdpOpen *)(uintptr_t)ref;
    if (selected) {
        job->length = job->address->ai_addrlen;
        memcpy(&job->local, job->address->ai_addr, job->length);
        job->io.s->local_addr_storage = job->local;
    }
    freeaddrinfo(job->addresses);
    return true;
}

bool ff_vive_udp_socket_options(uint64_t ref, uint64_t *reuse, uint64_t *broadcast, uint64_t *coverage,
                                uint64_t *dscp, uint64_t *buffer, uint64_t *ttl)
{
    UDPContext *s = ((UdpIO *)(uintptr_t)ref)->s;
    *reuse = s->reuse_socket;
    *broadcast = s->is_broadcast;
    *coverage = s->udplite_coverage;
    *dscp = s->dscp;
    *buffer = s->buffer_size;
    *ttl = s->ttl;
    return true;
}

bool ff_vive_udp_save_reuse(uint64_t ref)
{
    ((UdpIO *)(uintptr_t)ref)->s->reuse_socket = 1;
    return true;
}

bool ff_vive_udp_set_option(uint64_t ref, uint64_t kind, uint64_t value, uint64_t *status)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    int arg = (int)value;
    static const struct { int level, option; } options[] = {
        { SOL_SOCKET, SO_REUSEADDR },
#ifdef SO_BROADCAST
        { SOL_SOCKET, SO_BROADCAST },
#else
        { SOL_SOCKET, 0 },
#endif
        { IPPROTO_UDPLITE, UDPLITE_SEND_CSCOV }, { IPPROTO_UDPLITE, UDPLITE_RECV_CSCOV },
        { IPPROTO_IP, IP_TOS }, { SOL_SOCKET, SO_SNDBUF }, { SOL_SOCKET, SO_RCVBUF }
    };
#ifndef SO_BROADCAST
    if (kind == 1) { *status = AVERROR(ENOSYS); return true; }
#endif
    *status = setsockopt(io->fd, options[kind].level, options[kind].option, &arg, sizeof(arg)) < 0 ? ff_neterrno() : 0;
    return true;
}

bool ff_vive_udp_socket_log(uint64_t ref, uint64_t kind)
{
    URLContext *h = ((UdpIO *)(uintptr_t)ref)->h;
    static const struct { int level; const char *text; } messages[] = {
        { AV_LOG_ERROR, "socket" }, { AV_LOG_DEBUG, "setsockopt(IPV4/IPV6 MULTICAST TTL)" },
        { AV_LOG_ERROR, "setsockopt(IPV4/IPV6 MULTICAST TTL)" }, { AV_LOG_WARNING, "socket option UDPLITE_SEND_CSCOV not available" },
        { AV_LOG_WARNING, "socket option UDPLITE_RECV_CSCOV not available" }, { AV_LOG_ERROR, "bind failed" },
        { AV_LOG_ERROR, "setsockopt(SO_SNDBUF)" }, { AV_LOG_WARNING, "setsockopt(SO_RCVBUF)" },
        { AV_LOG_WARNING, "getsockopt(SO_RCVBUF)" }, { AV_LOG_ERROR, "connect" }
    };
    if (kind == 3 || kind == 4) av_log(h, messages[kind].level, "%s", messages[kind].text);
    else ff_log_net_error(h, messages[kind].level, messages[kind].text);
    return true;
}

bool ff_vive_udp_bind_socket(uint64_t ref, uint64_t group, uint64_t *status)
{
    UdpOpen *job = (UdpOpen *)(uintptr_t)ref;
    struct sockaddr_storage *address = group ? &job->io.s->dest_addr : &job->local;
    *status = bind(job->io.fd, (struct sockaddr *)address, job->length) < 0 ? ff_neterrno() : 0;
    return true;
}

bool ff_vive_udp_publish_port(uint64_t ref)
{
    UdpOpen *job = (UdpOpen *)(uintptr_t)ref;
    job->length = sizeof(job->local);
    getsockname(job->io.fd, (struct sockaddr *)&job->local, &job->length);
    job->io.s->local_port = udp_port(&job->local, job->length);
    return true;
}

bool ff_vive_udp_receive_capacity(uint64_t ref, uint64_t *status, uint64_t *bytes)
{
    int value = 0;
    socklen_t length = sizeof(value);
    *status = getsockopt(((UdpIO *)(uintptr_t)ref)->fd, SOL_SOCKET, SO_RCVBUF, &value, &length) < 0 ? ff_neterrno() : 0;
    *bytes = value;
    return true;
}

bool ff_vive_udp_buffer_notice(uint64_t ref, uint64_t smaller, uint64_t actual, uint64_t requested)
{
    URLContext *h = ((UdpIO *)(uintptr_t)ref)->h;
    if (smaller) av_log(h, AV_LOG_WARNING, "attempted to set receive buffer to size %d but it only ended up set as %d\n", (int)requested, (int)actual);
    else av_log(h, AV_LOG_DEBUG, "end receive buffer size reported is %d\n", (int)actual);
    return true;
}

bool ff_vive_udp_nonblocking(uint64_t ref)
{
    ff_socket_nonblock(((UdpIO *)(uintptr_t)ref)->fd, 1);
    return true;
}

bool ff_vive_udp_publish_fd(uint64_t ref)
{
    UdpIO *io = (UdpIO *)(uintptr_t)ref;
    io->s->udp_fd = io->fd;
    return true;
}
