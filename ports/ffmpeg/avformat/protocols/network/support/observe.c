/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Use only private loopback sockets and FFmpeg's real socket helpers. */
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/network.h"
#include "libavutil/log.h"
#include "libavutil/time.h"

static char receive_byte(int fd)
{
    struct pollfd p = { fd, POLLIN, 0 };
    char data = 0;
    if (poll(&p, 1, 2000) != 1 || recv(fd, &data, 1, 0) != 1) exit(2);
    return data;
}

static int stopped(void *p) { return --*(int *)p <= 0; }

static struct sockaddr_storage address(int family)
{
    struct sockaddr_storage ss = { .ss_family = family };
    if (family == AF_INET)
        ((struct sockaddr_in *)&ss)->sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    else
        ((struct sockaddr_in6 *)&ss)->sin6_addr = in6addr_loopback;
    return ss;
}
static socklen_t length(const struct sockaddr_storage *a)
{
    return a->ss_family == AF_INET ? sizeof(struct sockaddr_in) : sizeof(struct sockaddr_in6);
}
static int reserve(struct sockaddr_storage *ss, int listening)
{
    int fd = socket(ss->ss_family, SOCK_STREAM, 0);
    socklen_t len = length(ss);
    if (fd < 0 || bind(fd, (struct sockaddr *)ss, len) || getsockname(fd, (struct sockaddr *)ss, &len))
        exit(2);
    if (listening && listen(fd, 8)) exit(2);
    return fd;
}
static void *delayed_connect(void *arg)
{
    struct sockaddr_storage *s = arg;
    for (int i = 0; i < 1000; ++i) {
        int fd = socket(s->ss_family, SOCK_STREAM, 0);
        if (!connect(fd, (struct sockaddr *)s, length(s))) {
            send(fd, "x", 1, 0);
            close(fd);
            return NULL;
        }
        close(fd);
        av_usleep(1000);
    }
    return (void *)1;
}
static void socket_cases(void)
{
    int pair[2], tick;
    AVIOInterruptCB cancel = { stopped, &tick };
    URLContext h = { .filename = "local socket" };
    char c;
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, pair)) exit(2);
    printf("wait-empty %d\n", ff_network_wait_fd(pair[0], 0));
    printf("wait-write %d\n", ff_network_wait_fd(pair[0], 1));
    tick = 1;
    printf("wait-cancel %d\n", ff_network_wait_fd_timeout(pair[0], 0, 0, &cancel));
    printf("wait-expire %d\n", ff_network_wait_fd_timeout(pair[0], 0, 20, NULL));
    send(pair[1], "p", 1, 0);
    printf("wait-data %d\n", ff_network_wait_fd_timeout(pair[0], 0, 20, NULL));
    recv(pair[0], &c, 1, 0);
    close(pair[1]);
    printf("wait-hangup %d\n", ff_network_wait_fd(pair[0], 0));
    close(pair[0]);
    printf("wait-invalid %d\n", ff_network_wait_fd(pair[0], 0));
    tick = 2;
    printf("sleep-cancel %d\n", ff_network_sleep_interruptible(2000000, &cancel));
    printf("sleep-expire %d %d\n", ff_network_sleep_interruptible(20, NULL), ff_network_sleep_interruptible(-1, NULL));
    for (int n = 0; n < 2; ++n) {
        int family = n ? AF_INET6 : AF_INET;
        struct sockaddr_storage addr = address(family);
        int fd = ff_socket(family, SOCK_STREAM, 0, NULL);
        if (fd < 0) exit(2);
        printf("socket %d %d\n", n, !!(fcntl(fd, F_GETFD) & FD_CLOEXEC));
        printf("listen %d\n", ff_listen(fd, (struct sockaddr *)&addr, length(&addr), NULL));
        socklen_t len = length(&addr);
        getsockname(fd, (struct sockaddr *)&addr, &len);
        h.interrupt_callback = cancel;
        tick = 1;
        printf("accept-cancel %d\n", ff_accept(fd, 1, &h));
        h.interrupt_callback = (AVIOInterruptCB){0};
        printf("accept-expire %d\n", ff_accept(fd, 1, &h));
        int peer = ff_socket(family, SOCK_STREAM, 0, NULL);
        printf("connect %d\n", ff_listen_connect(peer, (struct sockaddr *)&addr, len, 300, &h, 0));
        int child = ff_accept(fd, 300, &h);
        if (child < 0) exit(2);
        send(peer, "v", 1, 0);
        char data = receive_byte(child);
        printf("accept-data %d %c\n", !!(fcntl(child, F_GETFL) & O_NONBLOCK), data);
        close(child); close(peer); close(fd);
        int rejected = ff_socket(family, SOCK_STREAM, 0, NULL);
        printf("connect-refused %d\n", ff_listen_connect(rejected, (struct sockaddr *)&addr, len, 300, &h, 1));
        close(rejected);
        addr = address(family);
        int reservation = reserve(&addr, 0);
        close(reservation);
        pthread_t thread;
        pthread_create(&thread, NULL, delayed_connect, &addr);
        fd = ff_socket(family, SOCK_STREAM, 0, NULL);
        child = ff_listen_bind(fd, (struct sockaddr *)&addr, length(&addr), 1500, &h);
        void *err;
        pthread_join(thread, &err);
        if (err || child < 0) exit(2);
        data = receive_byte(child);
        printf("listen-bind %d %c\n", fcntl(fd, F_GETFD) == -1, data);
        close(child);
    }
    const char *hosts[] = {"223.255.255.255", "224.0.0.0", "239.255.255.255", "240.0.0.0", "fe80::1", "ff00::", "ffff::"};
    for (int i = 0; i < 7; ++i) {
        struct addrinfo *entry;
        if (getaddrinfo(hosts[i], NULL, NULL, &entry)) exit(2);
        printf("multicast %s %d\n", hosts[i], !!ff_is_multicast_address(entry->ai_addr));
        freeaddrinfo(entry);
    }
}

typedef struct Callback {
    int mode, count, peak, family[16], descriptors[16];
} Callback;
static int customize(void *opaque, int fd, int family)
{
    Callback *c = opaque;
    int ix = c->count++;
    int alive = 1;
    for (int j = 0; j < ix; ++j)
        if (c->descriptors[j] != fd && fcntl(c->descriptors[j], F_GETFD) >= 0) ++alive;
    if (alive > c->peak) c->peak = alive;
    c->family[ix] = family == AF_INET ? 4 : 6;
    c->descriptors[ix] = fd;
    return c->mode == 2 || (c->mode == 1 && !ix) ? AVERROR(EACCES) : 0;
}
static void race(const char *shape, int parallel, int mode, int outcome)
{
    struct addrinfo nodes[16] = {{0}};
    struct sockaddr_storage sockets[16];
    int keep[16], count = strlen(shape), winner = -1;
    Callback log = { .mode = mode };
    URLContext h = { .filename = "fixture" };
    for (int i = 0; i < count; ++i) {
        int family = shape[i] == '6' ? AF_INET6 : AF_INET;
        sockets[i] = address(family);
        keep[i] = reserve(&sockets[i], i == outcome);
        nodes[i].ai_family = family;
        nodes[i].ai_socktype = mode == 3 ? SOCK_DGRAM : SOCK_STREAM;
        nodes[i].ai_addr = (struct sockaddr *)&sockets[i];
        nodes[i].ai_addrlen = length(&sockets[i]);
        nodes[i].ai_next = i + 1 < count ? &nodes[i + 1] : NULL;
    }
    int res = ff_connect_parallel(nodes, 300, parallel, &h, &winner, customize, &log);
    printf("race %s %d %d %d %d ", shape, parallel, mode, outcome, res);
    for (struct addrinfo *n = nodes; n; n = n->ai_next) printf("%d", (int)(n - nodes));
    printf(" ");
    for (int i = 0; i < log.count; ++i) printf("%d", log.family[i]);
    if (winner >= 0 && mode != 3) {
        char ch = 0;
        int connected = accept(keep[outcome], NULL, NULL);
        send(winner, "q", 1, 0);
        recv(connected, &ch, 1, 0);
        printf(" %c", ch); close(connected);
    }
    if (winner >= 0) close(winner);
    for (int i = 0; i < log.count; ++i)
        if (fcntl(log.descriptors[i], F_GETFD) != -1) exit(3);
    putchar('\n');
    for (int i = 0; i < count; ++i) close(keep[i]);
}

/* A full loopback listen queue leaves SYNs unacknowledged. Supply a second
 * live destination to exercise real simultaneous attempts and loser cleanup. */
static int stop_at_deadline(void *opaque)
{
    return av_gettime_relative() >= *(int64_t *)opaque;
}
static void race_staggered(void)
{
    struct sockaddr_storage slow = address(AF_INET), fast = address(AF_INET6);
    int held[64], n = 0, pending = 0;
    int full = reserve(&slow, 1), live = reserve(&fast, 1);
    int64_t deadline;
    URLContext h = { .filename = "queued local listener", .interrupt_callback = {stop_at_deadline, &deadline} };
    for (; n < 64; ++n) {
        held[n] = socket(AF_INET, SOCK_STREAM, 0);
        ff_socket_nonblock(held[n], 1);
        connect(held[n], (struct sockaddr *)&slow, length(&slow));
        struct pollfd p = {held[n], POLLOUT, 0};
        if (poll(&p, 1, 25) == 0) {
            ++n; pending = 1; break;
        }
    }
    if (pending) {
        struct addrinfo attempts[] = {
            { .ai_family = AF_INET, .ai_socktype = SOCK_STREAM, .ai_addr = (struct sockaddr *)&slow, .ai_addrlen = length(&slow) },
            { .ai_family = AF_INET6, .ai_socktype = SOCK_STREAM, .ai_addr = (struct sockaddr *)&fast, .ai_addrlen = length(&fast) },
        };
        attempts[0].ai_next = &attempts[1];
        Callback trace = {0};
        int fd = -1;
        deadline = av_gettime_relative() + 4000000;
        int res = ff_connect_parallel(attempts, 2500, 3, &h, &fd, customize, &trace);
        int others_closed = fd >= 0 && trace.count == 2 && fcntl(trace.descriptors[0], F_GETFD) < 0;
        printf("staggered %d %d %d %d\n", res, trace.count, trace.peak, others_closed);
        if (fd >= 0) close(fd);
        attempts[0].ai_next = NULL;
        deadline = av_gettime_relative() + 150000;
        trace = (Callback){0};
        fd = -1;
        res = ff_connect_parallel(attempts, 3000, 3, &h, &fd, customize, &trace);
        printf("race-cancel %d %d\n", res, fd == -1 && trace.count == 1 && fcntl(trace.descriptors[0], F_GETFD) < 0);
    } else {
        puts("staggered kernel did not retain a pending SYN");
    }
    for (int i = 0; i < n; ++i) close(held[i]);
    close(full); close(live);
}
int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc > 1) {
        char *row = NULL;
        size_t cap = 0;
        while (getline(&row, &cap, stdin) > 0) {
            row[strcspn(row, "\r\n")] = 0;
            char *host = strchr(row, 31);
            *host++ = 0;
            printf("%d\n", ff_http_match_no_proxy(!strcmp(row, "<null>") ? NULL : row,
                                                 !strcmp(host, "<null>") ? NULL : host));
        }
        free(row);
        return 0;
    }
    socket_cases();
    race_staggered();
    race("4446664", 1, 0, 6);
    race("6644466", 2, 1, 5);
    race("4664446", 9, 0, -1);
    race("4444", 3, 2, -1);
    race("666444", 2, 3, -1);
    return 0;
}
