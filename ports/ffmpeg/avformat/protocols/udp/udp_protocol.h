/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_udp.h>

typedef struct UdpIO {
    URLContext *h;
    UDPContext *s;
    int fd, size;
    uint8_t *dst;
    const uint8_t *src;
    UDPQueuedPacketHeader packet;
} UdpIO;

typedef struct UdpOpen {
    UdpIO io;
    const char *uri;
    char hostname[1024];
    int port;
    struct sockaddr_storage local;
    socklen_t length;
    struct addrinfo *addresses, *address;
} UdpOpen;

typedef struct UdpEndpoint {
    UdpIO io;
    const char *uri;
    const struct sockaddr *address;
} UdpEndpoint;

#include <udp_endpoint.h>
#include <udp_queue.h>
#include <udp_socket.h>
#include <udp_multicast.h>
#include <udp_lifecycle.h>

int ff_udp_get_local_port(URLContext *h)
{
    return ((UDPContext *)h->priv_data)->local_port;
}

void ff_udp_get_last_recv_addr(URLContext *h, struct sockaddr_storage *addr, socklen_t *length)
{
    UDPContext *s = h->priv_data;
    *addr = s->last_recv_addr;
    *length = s->last_recv_addr_len;
}

static int udp_get_file_handle(URLContext *h)
{
    return ((UDPContext *)h->priv_data)->udp_fd;
}
