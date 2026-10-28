// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _GNU_SOURCE
#include "http.h"

#include <arpa/inet.h>
#include <errno.h>
#include <poll.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

int natural_http_listen(uint16_t port, uint16_t *bound_port) {
    struct sockaddr_in address = {
        .sin_family = AF_INET,
        .sin_port = htons(port),
        .sin_addr.s_addr = htonl(INADDR_LOOPBACK)
    };
    int listener = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (listener < 0) return -1;
    socklen_t size = sizeof(address);
    if (bind(listener, (struct sockaddr *)&address, size) < 0 ||
        listen(listener, 16) < 0 ||
        getsockname(listener, (struct sockaddr *)&address, &size) < 0) {
        int error = errno;
        close(listener);
        errno = error;
        return -1;
    }
    *bound_port = ntohs(address.sin_port);
    return listener;
}

int natural_http_accept(int listener) {
    int client;
    do {
        client = accept4(listener, NULL, NULL, SOCK_NONBLOCK | SOCK_CLOEXEC);
    } while (client < 0 && errno == EINTR);
    return client;
}

static int64_t now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

static int wait_for(int client, short events, int64_t deadline) {
    struct pollfd fd = {.fd = client, .events = events};
    for (;;) {
        int64_t remaining = deadline - now_ms();
        if (remaining <= 0) {
            errno = ETIMEDOUT;
            return -1;
        }
        int ready = poll(&fd, 1, (int)remaining);
        if (ready > 0) return 0;
        if (ready < 0 && errno != EINTR) return -1;
    }
}

static ssize_t receive_request(int client, const uint8_t *collection, size_t collection_len,
                               uint8_t *wire, size_t wire_cap, struct natural_http_request *request,
                               struct natural_http_stock_request *stock,
                               struct natural_http_dynamic_request *dynamic, int timeout_ms) {
    int64_t deadline = now_ms() + timeout_ms;
    size_t size = 0;
    for (;;) {
        if (size == wire_cap) {
            errno = ENOBUFS;
            return -1;
        }
        if (wait_for(client, POLLIN, deadline) < 0) return -1;
        ssize_t n = recv(client, wire + size, wire_cap - size, 0);
        if (n < 0 && (errno == EAGAIN || errno == EINTR)) continue;
        if (n <= 0) {
            if (n == 0) errno = EPROTO;
            return -1;
        }
        size += (size_t)n;
        bool ok;
        if (dynamic) {
            ok = vive_natural_http_dynamic_request(wire, size, &request->method, &request->doc_at,
                                                   &request->doc_len, &request->body_at, &request->body_len,
                                                   &dynamic->show_deleted, &dynamic->selector_at,
                                                   &dynamic->selector_len, &dynamic->collection_at,
                                                   &dynamic->collection_len);
        } else if (stock) {
            ok = vive_natural_http_stock_request(wire, size, collection, collection_len,
                                                 &request->method, &request->doc_at, &request->doc_len,
                                                 &request->body_at, &request->body_len, &stock->show_deleted,
                                                 &stock->selector_at, &stock->selector_len);
        } else {
            ok = vive_natural_http_request(wire, size, collection, collection_len,
                                           &request->method, &request->doc_at, &request->doc_len,
                                           &request->body_at, &request->body_len);
        }
        if (!ok) {
            errno = EBADMSG;
            return -1;
        }
        if (request->method) return (ssize_t)size;
    }
}

ssize_t natural_http_receive(int client, const uint8_t *collection, size_t collection_len,
                             uint8_t *wire, size_t wire_cap, struct natural_http_request *request,
                             int timeout_ms) {
    return receive_request(client, collection, collection_len, wire, wire_cap, request, NULL, NULL, timeout_ms);
}

ssize_t natural_http_receive_stock(int client, const uint8_t *collection, size_t collection_len,
                                   uint8_t *wire, size_t wire_cap,
                                   struct natural_http_stock_request *request, int timeout_ms) {
    return receive_request(client, collection, collection_len, wire, wire_cap,
                           &request->request, request, NULL, timeout_ms);
}

ssize_t natural_http_receive_dynamic(int client, uint8_t *wire, size_t wire_cap,
                                     struct natural_http_dynamic_request *request, int timeout_ms) {
    return receive_request(client, NULL, 0, wire, wire_cap, &request->request, NULL, request, timeout_ms);
}

int natural_http_send(int client, const uint8_t *wire, size_t wire_len, int timeout_ms) {
    int64_t deadline = now_ms() + timeout_ms;
    size_t sent = 0;
    while (sent < wire_len) {
        if (wait_for(client, POLLOUT, deadline) < 0) return -1;
        ssize_t n = send(client, wire + sent, wire_len - sent, MSG_NOSIGNAL);
        if (n < 0 && (errno == EAGAIN || errno == EINTR)) continue;
        if (n <= 0) return -1;
        sent += (size_t)n;
    }
    return 0;
}
