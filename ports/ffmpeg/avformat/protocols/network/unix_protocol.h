/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_network.h>
#include <socket_transfer.h>

typedef struct UnixIO {
    URLContext *h;
    UnixContext *c;
    const char *name;
} UnixIO;

bool ff_vive_unix_address(uint64_t ref, uint64_t skip)
{
    UnixIO *io = (UnixIO *)(uintptr_t)ref;
    io->c->addr.sun_family = AF_UNIX;
    av_strlcpy(io->c->addr.sun_path, io->name + skip, sizeof(io->c->addr.sun_path));
    return true;
}

bool ff_vive_unix_socket(uint64_t ref, uint64_t *fd)
{
    UnixIO *io = (UnixIO *)(uintptr_t)ref;
    int result = ff_socket(AF_UNIX, io->c->type, 0, io->h);
    *fd = result < 0 ? ff_neterrno() : result;
    return true;
}

bool ff_vive_unix_timeout(uint64_t ref, uint64_t timeout)
{
    ((UnixIO *)(uintptr_t)ref)->c->timeout = (int)timeout;
    return true;
}

bool ff_vive_unix_bind(uint64_t ref, uint64_t fd, uint64_t *status)
{
    UnixIO *io = (UnixIO *)(uintptr_t)ref;
    *status = bind((int)fd, (struct sockaddr *)&io->c->addr, sizeof(io->c->addr)) ? ff_neterrno() : 0;
    return true;
}

bool ff_vive_unix_listen(uint64_t ref, uint64_t fd, uint64_t timeout, uint64_t *status)
{
    UnixIO *io = (UnixIO *)(uintptr_t)ref;
    *status = ff_listen_bind(fd, (struct sockaddr *)&io->c->addr, sizeof(io->c->addr), (int)timeout, io->h);
    return true;
}

bool ff_vive_unix_connect(uint64_t ref, uint64_t fd, uint64_t timeout, uint64_t *status)
{
    UnixIO *io = (UnixIO *)(uintptr_t)ref;
    *status = ff_listen_connect(fd, (struct sockaddr *)&io->c->addr, sizeof(io->c->addr), (int)timeout, io->h, 0);
    return true;
}

bool ff_vive_unix_publish(uint64_t ref, uint64_t fd, uint64_t packet)
{
    UnixIO *io = (UnixIO *)(uintptr_t)ref;
    io->c->fd = fd;
    io->h->is_streamed = 1;
    io->h->max_packet_size = packet;
    return true;
}

bool ff_vive_unix_unlink(uint64_t ref)
{
    unlink(((UnixIO *)(uintptr_t)ref)->c->addr.sun_path);
    return true;
}

static int unix_open(URLContext *h, const char *name, int flags)
{
    UnixIO io = { .h = h, .c = h->priv_data, .name = name };
    UnixContext *c = io.c;
    int kind = c->type == SOCK_STREAM ? 0 : c->type == SOCK_DGRAM ? 1 : c->type == SOCK_SEQPACKET ? 2 : 3;
    uint64_t status;
    return vive_url_unix_open((uintptr_t)&io, (const uint8_t *)name, strlen(name), c->timeout,
                              h->rw_timeout, c->listen, kind, c->pkt_size, h->max_packet_size,
                              AVERROR(EADDRINUSE), &status) ? (int)status : AVERROR_BUG;
}

static int unix_read(URLContext *h, uint8_t *buffer, int size)
{
    UnixContext *c = h->priv_data;
    return vive_socket_read(h, c->fd, VIVE_SOCKET_POLL, c->type == SOCK_STREAM, buffer, size);
}

static int unix_write(URLContext *h, const uint8_t *buffer, int size)
{
    return vive_socket_write(h, ((UnixContext *)h->priv_data)->fd, VIVE_SOCKET_POLL, buffer, size);
}

static int unix_close(URLContext *h)
{
    UnixIO io = { .h = h, .c = h->priv_data };
    return vive_url_unix_close((uintptr_t)&io, io.c->fd, io.c->listen) ? 0 : AVERROR_BUG;
}
