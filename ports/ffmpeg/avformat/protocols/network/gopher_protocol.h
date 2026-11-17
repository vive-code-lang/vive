/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_network.h>

typedef struct GopherIO {
    URLContext *h;
    GopherContext *c;
    char hostname[1024];
    uint8_t request[1024];
} GopherIO;

bool ff_vive_gopher_connect(uint64_t ref, uint64_t tls, uint64_t port, uint64_t *status)
{
    GopherIO *io = (GopherIO *)(uintptr_t)ref;
    URLContext *h = io->h;
    char endpoint[1024];
    ff_url_join(endpoint, sizeof(endpoint), tls ? "tls" : "tcp", NULL, io->hostname, (int)port, NULL);
    io->c->hd = NULL;
    *status = ffurl_open_whitelist(&io->c->hd, endpoint, AVIO_FLAG_READ_WRITE, &h->interrupt_callback,
                                   NULL, h->protocol_whitelist, h->protocol_blacklist, h);
    return true;
}

bool ff_vive_gopher_unsupported(uint64_t ref, uint64_t kind)
{
    GopherIO *io = (GopherIO *)(uintptr_t)ref;
    av_log(io->h, AV_LOG_WARNING, "Gopher protocol type '%c' not supported yet!\n", (int)kind);
    return true;
}

bool ff_vive_gopher_send(uint64_t ref, uint64_t count, uint64_t *status)
{
    GopherIO *io = (GopherIO *)(uintptr_t)ref;
    *status = ffurl_write(io->c->hd, io->request, count);
    return true;
}

bool ff_vive_gopher_close(uint64_t ref)
{
    ffurl_closep(&((GopherIO *)(uintptr_t)ref)->c->hd);
    return true;
}

static int gopher_open(URLContext *h, const char *uri, int flags)
{
    GopherIO io = { .h = h, .c = h->priv_data };
    char proto[10], auth[1024], path[1024];
    int port;
    uint64_t status;
    h->is_streamed = 1;
    av_url_split(proto, sizeof(proto), auth, sizeof(auth), io.hostname, sizeof(io.hostname),
                 &port, path, sizeof(path), uri);
    return vive_url_gopher_open((uintptr_t)&io, (const uint8_t *)proto, strlen(proto), (const uint8_t *)path,
                                strlen(path), io.request, sizeof(io.request), port, AVERROR(EINVAL),
                                AVERROR(EIO), &status) ? (int)status : AVERROR_BUG;
}
