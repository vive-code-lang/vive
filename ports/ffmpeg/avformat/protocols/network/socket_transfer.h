/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_SOCKET_TRANSFER_H
#define FFMPEG_VIVE_SOCKET_TRANSFER_H
#include <vive_url_network.h>

enum ViveSocketWait { VIVE_SOCKET_POLL, VIVE_SOCKET_TIMEOUT };

typedef struct ViveSocketIO {
    URLContext *h;
    int fd, size;
    enum ViveSocketWait wait;
    uint8_t *read_buffer;
    const uint8_t *write_buffer;
} ViveSocketIO;

static inline int vive_socket_read(URLContext *h, int fd, enum ViveSocketWait wait,
                                   bool stream, uint8_t *buf, int size)
{
    ViveSocketIO io = { .h = h, .fd = fd, .size = size, .wait = wait, .read_buffer = buf };
    uint64_t status;
    return vive_url_socket_io((uintptr_t)&io, h->flags & AVIO_FLAG_NONBLOCK, 0, stream,
                              AVERROR_EOF, &status) ? (int)status : AVERROR_BUG;
}

static inline int vive_socket_write(URLContext *h, int fd, enum ViveSocketWait wait, const uint8_t *buf, int size)
{
    ViveSocketIO io = { .h = h, .fd = fd, .size = size, .wait = wait, .write_buffer = buf };
    uint64_t status;
    return vive_url_socket_io((uintptr_t)&io, h->flags & AVIO_FLAG_NONBLOCK, 1, 0,
                              AVERROR_EOF, &status) ? (int)status : AVERROR_BUG;
}
#endif
