/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_tcp.h>
#include <socket_transfer.h>

typedef struct TcpIO {
    URLContext *h, **child;
    TCPContext *c;
    struct addrinfo *list, *address;
    const char *uri, *host;
    int fd, family;
} TcpIO;

bool ff_vive_tcp_initial(uint64_t ref, uint64_t timeout)
{
    ((TcpIO *)(uintptr_t)ref)->c->open_timeout = timeout;
    return true;
}

bool ff_vive_tcp_query(uint64_t ref, uint64_t at, uint64_t *status)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    *status = ff_parse_opts_from_query_string(io->c, io->uri + at, 1);
    return true;
}

bool ff_vive_tcp_settings(uint64_t ref, uint64_t *listening, uint64_t *timeout, uint64_t *listen_timeout)
{
    TCPContext *c = ((TcpIO *)(uintptr_t)ref)->c;
    *listening = c->listen;
    *timeout = c->rw_timeout;
    *listen_timeout = c->listen_timeout;
    return true;
}

bool ff_vive_tcp_timeout(uint64_t ref, uint64_t timeout)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    io->h->rw_timeout = io->c->open_timeout = timeout;
    return true;
}

bool ff_vive_tcp_resolve(uint64_t ref, uint64_t port, uint64_t passive, uint64_t *status)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    struct addrinfo hints = { 0 };
    char service[10];
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_flags = passive ? AI_PASSIVE : 0;
    snprintf(service, sizeof(service), "%d", (int)port);
    *status = getaddrinfo(*io->host ? io->host : NULL, service, &hints, &io->list);
    if (!*status) {
        io->address = io->list;
#if HAVE_STRUCT_SOCKADDR_IN6
        /* iOS 9 can omit the IPv6 port for a resolved IPv4 literal. */
        if (io->address->ai_family == AF_INET6) {
            struct sockaddr_in6 *v6 = (struct sockaddr_in6 *)io->address->ai_addr;
            if (!v6->sin6_port) v6->sin6_port = htons(port);
        }
#endif
    }
    return true;
}

bool ff_vive_tcp_log(uint64_t ref, uint64_t kind, uint64_t status)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    if (kind)
        av_log(io->h, AV_LOG_ERROR, "Failed to resolve hostname %s: %s\n", io->host, gai_strerror((int)status));
    else
        av_log(io->h, AV_LOG_ERROR, "Port missing in uri\n");
    return true;
}

bool ff_vive_tcp_advance(uint64_t ref, uint64_t *more)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    io->address = io->address->ai_next;
    *more = io->address != NULL;
    return true;
}

bool ff_vive_tcp_socket(uint64_t ref, uint64_t *fd)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    struct addrinfo *a = io->address;
    int result = ff_socket(a->ai_family, a->ai_socktype, a->ai_protocol, io->h);
    *fd = result < 0 ? ff_neterrno() : result;
    return true;
}

bool ff_vive_tcp_local_lookup(uint64_t ref, uint64_t *status)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    struct addrinfo hints = { 0 };
    hints.ai_family = io->family;
    hints.ai_socktype = SOCK_STREAM;
    *status = getaddrinfo(io->c->local_addr, io->c->local_port, &hints, &io->list);
    if (!*status) io->address = io->list;
    return true;
}

bool ff_vive_tcp_local_bind(uint64_t ref, uint64_t *status)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    *status = bind(io->fd, io->address->ai_addr, io->address->ai_addrlen);
    return true;
}

bool ff_vive_tcp_free_addresses(uint64_t ref)
{
    freeaddrinfo(((TcpIO *)(uintptr_t)ref)->list);
    return true;
}

bool ff_vive_tcp_tune_log(uint64_t ref, uint64_t kind, uint64_t status)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    if (!kind)
        av_log(io->c, AV_LOG_ERROR, "Failed to getaddrinfo local addr: %s port: %s err: %s\n",
               io->c->local_addr, io->c->local_port, gai_strerror((int)status));
    else
        ff_log_net_error(io->c, AV_LOG_ERROR, "bind local failed");
    return true;
}

bool ff_vive_tcp_set_option(uint64_t ref, uint64_t index)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    TCPContext *c = io->c;
    struct { int level, option, value; const char *label; } settings[] = {
        { SOL_SOCKET, SO_RCVBUF, c->recv_buffer_size, "setsockopt(SO_RCVBUF)" },
        { SOL_SOCKET, SO_SNDBUF, c->send_buffer_size, "setsockopt(SO_SNDBUF)" },
        { IPPROTO_TCP, TCP_NODELAY, c->tcp_nodelay, "setsockopt(TCP_NODELAY)" },
        { SOL_SOCKET, SO_KEEPALIVE, c->tcp_keepalive, "setsockopt(SO_KEEPALIVE)" },
#if !HAVE_WINSOCK2_H
        { IPPROTO_TCP, TCP_MAXSEG, c->tcp_mss, "setsockopt(TCP_MAXSEG)" },
#endif
    };
    if (setsockopt(io->fd, settings[index].level, settings[index].option,
                   (const void *)&settings[index].value, sizeof(int)))
        ff_log_net_error(c, AV_LOG_WARNING, settings[index].label);
    return true;
}

static int customize_fd(void *opaque, int fd, int family)
{
    TCPContext *c = opaque;
    TcpIO io = { .c = c, .fd = fd, .family = family };
    uint64_t result;
#if !HAVE_WINSOCK2_H
    const int mss = c->tcp_mss;
#else
    const int mss = -1;
#endif
    return vive_url_tcp_configure((uintptr_t)&io, c->local_addr || c->local_port, c->recv_buffer_size,
                                  c->send_buffer_size, c->tcp_nodelay, c->tcp_keepalive, mss, &result)
           ? (int)result : AVERROR_BUG;
}

bool ff_vive_tcp_options(uint64_t ref, uint64_t fd)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    customize_fd(io->c, fd, io->address->ai_family);
    return true;
}

bool ff_vive_tcp_listen(uint64_t ref, uint64_t fd, uint64_t *status)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    *status = ff_listen(fd, io->address->ai_addr, io->address->ai_addrlen, io->h);
    return true;
}

bool ff_vive_tcp_bind_listen(uint64_t ref, uint64_t fd, uint64_t timeout, uint64_t *status)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    *status = ff_listen_bind(fd, io->address->ai_addr, io->address->ai_addrlen, (int)timeout, io->h);
    return true;
}

bool ff_vive_tcp_connect(uint64_t ref, uint64_t timeout, uint64_t simultaneous, uint64_t *status, uint64_t *fd)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    int connected = -1;
    *status = ff_connect_parallel(io->list, (int)timeout, simultaneous, io->h, &connected, customize_fd, io->c);
    *fd = connected;
    return true;
}

bool ff_vive_tcp_commit(uint64_t ref, uint64_t fd)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    io->h->is_streamed = 1;
    io->c->fd = fd;
    return true;
}

bool ff_vive_tcp_create_client(uint64_t ref, uint64_t *status)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    *status = ffurl_alloc(io->child, io->h->filename, io->h->flags, &io->h->interrupt_callback);
    return true;
}

bool ff_vive_tcp_accept(uint64_t ref, uint64_t *fd)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    *fd = ff_accept(io->c->fd, io->c->listen_timeout, io->h);
    return true;
}

bool ff_vive_tcp_drop_client(uint64_t ref)
{
    ffurl_closep(((TcpIO *)(uintptr_t)ref)->child);
    return true;
}

bool ff_vive_tcp_commit_client(uint64_t ref, uint64_t fd)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    ((TCPContext *)(*io->child)->priv_data)->fd = fd;
    return true;
}

bool ff_vive_tcp_shutdown(uint64_t ref, uint64_t mode, uint64_t *status)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    static const int modes[] = { SHUT_RD, SHUT_WR, SHUT_RDWR };
    *status = shutdown(io->c->fd, modes[mode]);
    return true;
}

bool ff_vive_tcp_window(uint64_t ref, uint64_t *size)
{
    TcpIO *io = (TcpIO *)(uintptr_t)ref;
    int window;
    socklen_t length = sizeof(window);
    *size = getsockopt(io->c->fd, SOL_SOCKET, SO_RCVBUF, &window, &length) ? ff_neterrno() : window;
    return true;
}

static int tcp_open(URLContext *h, const char *uri, int flags)
{
    char hostname[1024], proto[1024], path[1024];
    int port;
    uint64_t status;
    TcpIO io = { .h = h, .c = h->priv_data, .uri = uri, .host = hostname };
    av_url_split(proto, sizeof(proto), NULL, 0, hostname, sizeof(hostname), &port, path, sizeof(path), uri);
    return vive_url_tcp_open((uintptr_t)&io, (const uint8_t *)uri, strlen(uri), (const uint8_t *)proto,
                             strlen(proto), port, AVERROR(EINVAL), AVERROR(EIO), &status) ? (int)status : AVERROR_BUG;
}

static int tcp_accept(URLContext *h, URLContext **client)
{
    TcpIO io = { .h = h, .c = h->priv_data, .child = client };
    uint64_t status;
    av_assert0(io.c->listen);
    return vive_url_tcp_accept((uintptr_t)&io, &status) ? (int)status : AVERROR_BUG;
}

static int tcp_read(URLContext *h, uint8_t *buf, int size)
{
    return vive_socket_read(h, ((TCPContext *)h->priv_data)->fd, VIVE_SOCKET_TIMEOUT, true, buf, size);
}

static int tcp_write(URLContext *h, const uint8_t *buf, int size)
{
    return vive_socket_write(h, ((TCPContext *)h->priv_data)->fd, VIVE_SOCKET_TIMEOUT, buf, size);
}

static int tcp_shutdown(URLContext *h, int flags)
{
    TcpIO io = { .h = h, .c = h->priv_data };
    uint64_t status;
    return vive_url_tcp_shutdown((uintptr_t)&io, flags, &status) ? (int)status : AVERROR_BUG;
}

static int tcp_get_window_size(URLContext *h)
{
    TcpIO io = { .h = h, .c = h->priv_data };
    uint64_t status;
    return vive_url_tcp_window((uintptr_t)&io, HAVE_WINSOCK2_H, io.c->recv_buffer_size, AVERROR(ENOSYS), &status)
           ? (int)status : AVERROR_BUG;
}
