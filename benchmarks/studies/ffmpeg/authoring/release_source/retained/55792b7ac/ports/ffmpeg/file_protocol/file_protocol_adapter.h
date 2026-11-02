/* Included by libavformat/file.c. SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include "file_protocol.h"

typedef struct ViveFileCall {
    URLContext *url;
    const char *name;
#if !(HAVE_ACCESS && defined(R_OK))
    struct stat permissions;
#endif
} ViveFileCall;

bool ff_vive_proto_open(uint64_t host, uint64_t offset, uint64_t mode, uint64_t truncate, uint64_t *result)
{
    const ViveFileCall *call = (const ViveFileCall *)(uintptr_t)host;
    static const int modes[] = { O_RDONLY, O_WRONLY | O_CREAT, O_RDWR | O_CREAT };
    int flags = modes[mode] | (truncate ? O_TRUNC : 0);
#ifdef O_BINARY
    flags |= O_BINARY;
#endif
    int fd = avpriv_open(call->name + offset, flags, 0666);
    *result = fd < 0 ? AVERROR(errno) : fd;
    return true;
}

bool ff_vive_proto_dup(uint64_t host, uint64_t original, uint64_t *result)
{
#if CONFIG_FD_PROTOCOL || CONFIG_PIPE_PROTOCOL
    const ViveFileCall *call = (const ViveFileCall *)(uintptr_t)host;
    int fd = fd_dup(call->url, (int)(uint32_t)original);
    *result = fd < 0 ? AVERROR(errno) : fd;
#else
    *result = AVERROR(ENOSYS);
#endif
    return true;
}

bool ff_vive_proto_stat(uint64_t fd, uint64_t *kind, uint64_t *size, uint64_t *result)
{
    struct stat st;
    if (fstat((int)(uint32_t)fd, &st) < 0) {
        *result = AVERROR(errno);
        *kind = *size = 0;
    } else {
        *result = 0;
        *kind = S_ISREG(st.st_mode) ? 1 : S_ISBLK(st.st_mode) ? 2 : S_ISFIFO(st.st_mode) ? 3 : 0;
        *size = st.st_size;
    }
    return true;
}

bool ff_vive_proto_close(uint64_t fd, uint64_t *result)
{
    *result = close((int)fd) < 0 ? AVERROR(errno) : 0;
    return true;
}

bool ff_vive_proto_seek(uint64_t fd, uint64_t pos, uint64_t whence, uint64_t *result)
{
    int64_t offset = lseek((int)fd, (int64_t)pos, (int)whence);
    *result = offset < 0 ? AVERROR(errno) : offset;
    return true;
}

bool ff_vive_proto_access(uint64_t host, uint64_t offset, uint64_t which, uint64_t *result)
{
    ViveFileCall *call = (ViveFileCall *)(uintptr_t)host;
    const char *path = call->name + offset;
#if HAVE_ACCESS && defined(R_OK)
    static const int modes[] = { F_OK, R_OK, W_OK };
    *result = access(path, modes[which]) < 0 ? AVERROR(errno) : 0;
#else
    if (!which)
        *result = stat(path, &call->permissions) < 0 ? AVERROR(errno) : 0;
    else
        *result = call->permissions.st_mode & (which == 1 ? S_IRUSR : S_IWUSR) ? 0 : AVERROR(EACCES);
#endif
    return true;
}

static int vive_open_kind(URLContext *h, const char *name, int flags, unsigned kind)
{
    FileContext *c = h->priv_data;
    ViveFileCall call = { .url = h, .name = name };
    uint64_t fd, stream, min, max, result;
    if (!vive_protocol_open(c->vive_owner, sizeof(c->vive_owner), (const uint8_t *)name, strlen(name),
                            (uintptr_t)&call, kind, flags, c->fd, c->trunc, c->pkt_size, c->seekable,
                            h->min_packet_size, h->max_packet_size, LONG_MAX, AVERROR(EINVAL),
                            &fd, &stream, &min, &max, &result))
        return AVERROR_EXTERNAL;
    if ((int64_t)result < 0) {
        if (kind == 2 && (int64_t)result == AVERROR(EINVAL))
            av_log(h, AV_LOG_ERROR, "Doesn't support pass file descriptor via URL, please set it via -fd {num}\n");
        return (int)(int64_t)result;
    }
    c->fd = fd;
    h->is_streamed = stream;
    h->min_packet_size = min;
    h->max_packet_size = max;
    return 0;
}

#if CONFIG_FILE_PROTOCOL
static int vive_file_open(URLContext *h, const char *name, int flags) { return vive_open_kind(h, name, flags, 0); }
#endif
#if CONFIG_PIPE_PROTOCOL
static int vive_pipe_open(URLContext *h, const char *name, int flags) { return vive_open_kind(h, name, flags, 1); }
#endif
#if CONFIG_FD_PROTOCOL
static int vive_fd_open(URLContext *h, const char *name, int flags)   { return vive_open_kind(h, name, flags, 2); }
#endif

static int vive_file_io(URLContext *h, uint8_t *dst, const uint8_t *src, int size, int reading)
{
    const FileContext *c = h->priv_data;
    uint64_t fd, count, result;
    if (size < 0 || !vive_protocol_window(c->vive_owner, sizeof(c->vive_owner), reading ? dst : src,
                                         size, c->blocksize, &fd, &count))
        return AVERROR(EINVAL);
    int actual = reading ? read((int)fd, dst, count) : write((int)fd, src, count);
    return vive_protocol_io_result(actual, AVERROR(errno), reading, c->follow, AVERROR_EOF,
                                   AVERROR(EAGAIN), &result) ? (int)(int64_t)result : AVERROR_EXTERNAL;
}

static int vive_file_read(URLContext *h, uint8_t *buf, int size) { return vive_file_io(h, buf, NULL, size, 1); }
static int vive_file_write(URLContext *h, const uint8_t *buf, int size) { return vive_file_io(h, NULL, buf, size, 0); }

static int vive_file_close(URLContext *h)
{
    FileContext *c = h->priv_data;
    uint64_t result;
    return vive_protocol_close(c->vive_owner, sizeof(c->vive_owner), &result) ? (int)(int64_t)result : AVERROR_EXTERNAL;
}

static int vive_file_get_handle(URLContext *h)
{
    const FileContext *c = h->priv_data;
    uint64_t fd;
    return vive_protocol_handle(c->vive_owner, sizeof(c->vive_owner), &fd) ? (int)fd : AVERROR(EBADF);
}

static int64_t vive_file_seek(URLContext *h, int64_t pos, int whence)
{
    const FileContext *c = h->priv_data;
    uint64_t result;
    return vive_protocol_seek(c->vive_owner, sizeof(c->vive_owner), pos, whence, AVSEEK_SIZE, &result)
        ? (int64_t)result : AVERROR_EXTERNAL;
}

static int vive_file_check(URLContext *h, int mask)
{
    ViveFileCall call = { .url = h, .name = h->filename };
    uint64_t result;
    return vive_protocol_check((uintptr_t)&call, (const uint8_t *)call.name, strlen(call.name), mask, &result)
        ? (int)(int64_t)result : AVERROR_EXTERNAL;
}
