/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_network_support.h>

typedef struct ViveNetwork {
    void *logctx;
    URLContext *h;
    AVIOInterruptCB *interrupt;
    const struct sockaddr *addr;
    socklen_t addrlen;
    int fd, family, type, proto;
    int (*customize)(void *, int, int);
    void *customize_ctx;
    int *winner;
    struct pollfd pollers[3];
} ViveNetwork;
#define NET_JOB ((ViveNetwork *)(uintptr_t)ref)
#define NET_ADDRESS(n) ((struct addrinfo *)(uintptr_t)(n))

bool ff_vive_net_clock(uint64_t *now)
{
    *now = av_gettime_relative();
    return true;
}
bool ff_vive_net_sleep(uint64_t duration)
{
    av_usleep(duration);
    return true;
}
bool ff_vive_net_interrupt(uint64_t ref, uint64_t *stop)
{
    *stop = ff_check_interrupt(NET_JOB->interrupt);
    return true;
}
bool ff_vive_net_poll(uint64_t ref, uint64_t count, uint64_t delay, uint64_t *status)
{
    int n = poll(NET_JOB->pollers, count, delay);
    *status = n < 0 ? ff_neterrno() : n;
    return true;
}
bool ff_vive_net_revents(uint64_t ref, uint64_t index, uint64_t *events)
{
    *events = NET_JOB->pollers[index].revents;
    return true;
}
bool ff_vive_net_create(uint64_t ref, uint64_t atomic, uint64_t *descriptor, uint64_t *error)
{
    ViveNetwork *q = NET_JOB;
    int type = q->type;
#ifdef SOCK_CLOEXEC
    if (atomic)
        type |= SOCK_CLOEXEC;
#endif
    int fd = socket(q->family, type, q->proto);
    *descriptor = fd;
    *error = fd == -1 ? errno : 0;
    return true;
}
bool ff_vive_net_fd_cloexec(uint64_t ref, uint64_t fd, uint64_t *status)
{
#if HAVE_FCNTL
    *status = fcntl(fd, F_SETFD, FD_CLOEXEC);
#else
    *status = 0;
#endif
    return true;
}
bool ff_vive_net_fd_sigpipe(uint64_t ref, uint64_t fd, uint64_t *status)
{
#ifdef SO_NOSIGPIPE
    *status = setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &(int){1}, sizeof(int));
#else
    *status = 0;
#endif
    return true;
}
bool ff_vive_net_notice(uint64_t ref, uint64_t kind, uint64_t status)
{
    ViveNetwork *q = NET_JOB;
    switch (kind) {
    case 0: av_log(q->logctx, AV_LOG_DEBUG, "Failed to set close on exec\n"); break;
    case 1: av_log(q->logctx, AV_LOG_WARNING, "setsockopt(SO_NOSIGPIPE) failed\n"); break;
    case 2: av_log(q->logctx, AV_LOG_WARNING, "setsockopt(SO_REUSEADDR) failed\n"); break;
    case 3: av_log(q->logctx, AV_LOG_DEBUG, "ff_socket_nonblock failed\n"); break;
    case 4: av_log(q->h, AV_LOG_WARNING, "Connection to %s failed (%s), trying next address\n", q->h->filename, av_err2str((int)status)); break;
    case 5: av_log(q->h, AV_LOG_ERROR, "Connection to %s failed: %s\n", q->h->filename, av_err2str((int)status)); break;
    case 7: av_log(q->h, AV_LOG_VERBOSE, "Connected attempt failed: %s\n", av_err2str((int)status)); break;
    }
    return true;
}
bool ff_vive_net_reuse(uint64_t ref, uint64_t *status)
{
    int one = 1;
    *status = setsockopt(NET_JOB->fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    return true;
}
bool ff_vive_net_bind(uint64_t ref, uint64_t *status)
{
    ViveNetwork *q = NET_JOB;
    *status = bind(q->fd, q->addr, q->addrlen) ? ff_neterrno() : 0;
    return true;
}
bool ff_vive_net_listen(uint64_t ref, uint64_t *status)
{
    *status = listen(NET_JOB->fd, 1) ? ff_neterrno() : 0;
    return true;
}
bool ff_vive_net_accept(uint64_t ref, uint64_t *fd)
{
    int child = accept(NET_JOB->fd, NULL, NULL);
    *fd = child < 0 ? ff_neterrno() : child;
    return true;
}
bool ff_vive_net_nonblock(uint64_t ref, uint64_t fd, uint64_t *status)
{
    *status = ff_socket_nonblock(fd, 1);
    return true;
}
bool ff_vive_net_close_fd(uint64_t fd)
{
    closesocket((int)fd);
    return true;
}
bool ff_vive_net_connect(uint64_t ref, uint64_t fd, uint64_t node, uint64_t *status)
{
    ViveNetwork *q = NET_JOB;
    struct addrinfo *a = NET_ADDRESS(node);
    int ret = connect(fd, a ? a->ai_addr : q->addr, a ? a->ai_addrlen : q->addrlen);
    *status = ret ? ff_neterrno() : 0;
    return true;
}
bool ff_vive_net_error(uint64_t ref, uint64_t fd, uint64_t *status)
{
    int code;
    socklen_t len = sizeof(code);
    *status = getsockopt(fd, SOL_SOCKET, SO_ERROR, &code, &len) ? ff_neterrno() : AVERROR(code);
    return true;
}
bool ff_vive_net_next(uint64_t node, uint64_t *next)
{
    *next = (uintptr_t)NET_ADDRESS(node)->ai_next;
    return true;
}
bool ff_vive_net_family(uint64_t node, uint64_t *family)
{
    *family = NET_ADDRESS(node)->ai_family;
    return true;
}
bool ff_vive_net_set_next(uint64_t node, uint64_t next)
{
    NET_ADDRESS(node)->ai_next = NET_ADDRESS(next);
    return true;
}
bool ff_vive_net_address_log(uint64_t ref, uint64_t node, uint64_t kind, uint64_t status)
{
    URLContext *h = NET_JOB->h;
    struct addrinfo *a = NET_ADDRESS(node);
    char host[100], port[20];
    if (a)
        getnameinfo(a->ai_addr, a->ai_addrlen, host, sizeof(host), port, sizeof(port), NI_NUMERICHOST | NI_NUMERICSERV);
    switch (kind) {
    case 0: av_log(h, AV_LOG_DEBUG, "Original list of addresses:\n"); break;
    case 1: av_log(h, AV_LOG_DEBUG, "Interleaved list of addresses:\n"); break;
    case 2: av_log(h, AV_LOG_DEBUG, "Address %s port %s\n", host, port); break;
    case 3: av_log(h, AV_LOG_VERBOSE, "Starting connection attempt to %s port %s\n", host, port); break;
    case 4: av_log(h, AV_LOG_VERBOSE, "Successfully connected to %s port %s\n", host, port); break;
    case 5: av_log(h, AV_LOG_VERBOSE, "Connection attempt to %s port %s failed: %s\n", host, port, av_err2str((int)status)); break;
    }
    return true;
}
bool ff_vive_net_race_socket(uint64_t ref, uint64_t node, uint64_t *descriptor, uint64_t *error)
{
    struct addrinfo *a = NET_ADDRESS(node);
    int fd = ff_socket(a->ai_family, a->ai_socktype, a->ai_protocol, NET_JOB->h);
    *descriptor = fd;
    *error = fd < 0 ? ff_neterrno() : 0;
    return true;
}
bool ff_vive_net_customize(uint64_t ref, uint64_t fd, uint64_t node, uint64_t *status)
{
    ViveNetwork *q = NET_JOB;
    *status = q->customize ? q->customize(q->customize_ctx, fd, NET_ADDRESS(node)->ai_family) : 0;
    return true;
}
bool ff_vive_net_watch(uint64_t ref, uint64_t index, uint64_t fd)
{
    NET_JOB->pollers[index] = (struct pollfd){ .fd = fd, .events = POLLOUT };
    return true;
}
bool ff_vive_net_publish(uint64_t ref, uint64_t fd)
{
    *NET_JOB->winner = fd;
    return true;
}

int ff_network_wait_fd(int fd, int writing)
{
    int events = writing ? POLLOUT : POLLIN;
    ViveNetwork q = { .pollers = {{fd, events, 0}} };
    uint64_t status;
    return vive_net_wait_once((uintptr_t)&q, POLLING_TIME, events | POLLERR | POLLHUP, AVERROR(EAGAIN),
                              &status) ? (int)status : AVERROR_BUG;
}
int ff_network_wait_fd_timeout(int fd, int writing, int64_t timeout, AVIOInterruptCB *interrupt)
{
    int events = writing ? POLLOUT : POLLIN;
    ViveNetwork q = { .pollers = {{fd, events, 0}}, .interrupt = interrupt };
    uint64_t status;
    return vive_net_wait_timeout((uintptr_t)&q, timeout, POLLING_TIME, events | POLLERR | POLLHUP,
                                 AVERROR(EAGAIN), AVERROR(ETIMEDOUT), AVERROR_EXIT, &status) ? (int)status : AVERROR_BUG;
}
int ff_network_sleep_interruptible(int64_t timeout, AVIOInterruptCB *interrupt)
{
    ViveNetwork q = { .interrupt = interrupt };
    uint64_t status;
    return vive_net_sleep_interruptible((uintptr_t)&q, timeout, POLLING_TIME, AVERROR(ETIMEDOUT),
                                       AVERROR_EXIT, &status) ? (int)status : AVERROR_BUG;
}
int ff_is_multicast_address(struct sockaddr *addr)
{
    unsigned family = 0, first = 0;
    uint64_t result;
    if (addr->sa_family == AF_INET) {
        family = 4;
        first = ntohl(((struct sockaddr_in *)addr)->sin_addr.s_addr) >> 24;
    }
#if HAVE_STRUCT_SOCKADDR_IN6
    if (addr->sa_family == AF_INET6) {
        family = 6;
        first = ((struct sockaddr_in6 *)addr)->sin6_addr.s6_addr[0];
    }
#endif
    return vive_net_multicast(family, first, &result) && result;
}
int ff_socket(int af, int type, int proto, void *logctx)
{
    ViveNetwork q = { .logctx = logctx, .family = af, .type = type, .proto = proto };
    int atomic = 0, sigpipe = 0;
#ifdef SOCK_CLOEXEC
    atomic = 1;
#endif
#ifdef SO_NOSIGPIPE
    sigpipe = 1;
#endif
    uint64_t fd;
    return vive_net_socket((uintptr_t)&q, atomic, HAVE_FCNTL, sigpipe, EINVAL, &fd) ? (int)fd : -1;
}
int ff_listen(int fd, const struct sockaddr *addr, socklen_t addrlen, void *logctx)
{
    ViveNetwork q = { .fd = fd, .addr = addr, .addrlen = addrlen, .logctx = logctx };
    uint64_t status;
    return vive_net_listen_socket((uintptr_t)&q, &status) ? (int)status : AVERROR_BUG;
}
int ff_accept(int fd, int timeout, URLContext *h)
{
    ViveNetwork q = { .fd = fd, .pollers = {{fd, POLLIN, 0}}, .logctx = h, .interrupt = &h->interrupt_callback };
    uint64_t child;
    return vive_net_accept_socket((uintptr_t)&q, timeout, POLLING_TIME, AVERROR(EINTR),
                                  AVERROR(ETIMEDOUT), AVERROR_EXIT, &child) ? (int)child : AVERROR_BUG;
}
int ff_listen_bind(int fd, const struct sockaddr *addr, socklen_t addrlen, int timeout, URLContext *h)
{
    ViveNetwork q = { .fd = fd, .addr = addr, .addrlen = addrlen, .logctx = h,
                      .interrupt = &h->interrupt_callback, .pollers = {{fd, POLLIN, 0}} };
    uint64_t status;
    return vive_net_listen_bind((uintptr_t)&q, fd, timeout, POLLING_TIME, AVERROR(EINTR),
                                AVERROR(ETIMEDOUT), AVERROR_EXIT, &status) ? (int)status : AVERROR_BUG;
}
int ff_listen_connect(int fd, const struct sockaddr *addr, socklen_t addrlen, int timeout, URLContext *h, int next)
{
    ViveNetwork q = { .fd = fd, .addr = addr, .addrlen = addrlen, .h = h, .logctx = h,
                      .interrupt = &h->interrupt_callback, .pollers = {{fd, POLLOUT, 0}} };
    uint64_t status;
    return vive_net_listen_connect((uintptr_t)&q, fd, timeout, POLLING_TIME, AVERROR(EAGAIN), AVERROR(EINTR),
                 AVERROR(EINPROGRESS), AVERROR(ETIMEDOUT), AVERROR_EXIT, next, &status) ? (int)status : AVERROR_BUG;
}
int ff_connect_parallel(struct addrinfo *addrs, int timeout, int parallel, URLContext *h, int *fd,
                        int (*customize_fd)(void *, int, int), void *customize_ctx)
{
    ViveNetwork q = { .h = h, .logctx = h, .interrupt = &h->interrupt_callback, .winner = fd,
                      .customize = customize_fd, .customize_ctx = customize_ctx };
    uint8_t slots[FF_ARRAY_ELEMS(q.pollers) * 32];
    uint64_t status;
    return vive_net_connect_race((uintptr_t)&q, (uintptr_t)addrs, slots, sizeof(slots), timeout,
        parallel, POLLING_TIME, 200000, AVERROR(EAGAIN), AVERROR(EINTR), AVERROR(EINPROGRESS),
        AVERROR(ETIMEDOUT), AVERROR_EXIT, AVERROR(ECONNREFUSED), AVERROR(EIO), &status) ? (int)status : AVERROR_BUG;
}
int ff_http_match_no_proxy(const char *patterns, const char *host)
{
    uint64_t yes;
    return patterns && host && vive_net_no_proxy((const uint8_t *)patterns, strlen(patterns),
                                                 (const uint8_t *)host, strlen(host), &yes) && yes;
}
