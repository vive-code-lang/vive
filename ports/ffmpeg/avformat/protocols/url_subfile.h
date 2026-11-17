/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_protocols.h>

typedef struct SubfileIO {
    URLContext *h;
    SubfileContext *child;
    const char *filename;
    AVDictionary **options;
    int flags;
    unsigned char *buffer;
} SubfileIO;

bool ff_vive_url_sub_open(uint64_t ref, uint64_t skip, uint64_t *status)
{
    SubfileIO *io = (SubfileIO *)(uintptr_t)ref;
    URLContext *h = io->h;
    *status = ffurl_open_whitelist(&io->child->h, io->filename + skip, io->flags, &h->interrupt_callback,
                                   io->options, h->protocol_whitelist, h->protocol_blacklist, h);
    return true;
}

bool ff_vive_url_sub_close(uint64_t ref, uint64_t *status)
{
    SubfileIO *io = (SubfileIO *)(uintptr_t)ref;
    *status = ffurl_closep(&io->child->h);
    return true;
}

bool ff_vive_url_sub_seek(uint64_t ref, uint64_t pos, uint64_t whence, uint64_t *actual)
{
    SubfileIO *io = (SubfileIO *)(uintptr_t)ref;
    *actual = ffurl_seek(io->child->h, pos, whence);
    return true;
}

bool ff_vive_url_sub_read(uint64_t ref, uint64_t count, uint64_t *actual)
{
    SubfileIO *io = (SubfileIO *)(uintptr_t)ref;
    *actual = ffurl_read(io->child->h, io->buffer, count);
    return true;
}

bool ff_vive_url_sub_position(uint64_t ref, uint64_t pos)
{
    ((SubfileIO *)(uintptr_t)ref)->child->pos = pos;
    return true;
}

bool ff_vive_url_sub_end(uint64_t ref, uint64_t end)
{
    ((SubfileIO *)(uintptr_t)ref)->child->end = end;
    return true;
}

bool ff_vive_url_sub_log(uint64_t ref, uint64_t bad_range, uint64_t error)
{
    SubfileIO *io = (SubfileIO *)(uintptr_t)ref;
    if (bad_range)
        av_log(io->h, AV_LOG_ERROR, "end before start\n");
    else
        av_log(io->h, AV_LOG_ERROR, "Impossible to seek in file: %s\n", av_err2str((int)error));
    return true;
}

static int subfile_open(URLContext *h, const char *filename, int flags, AVDictionary **options)
{
    SubfileIO io = { h, h->priv_data, filename, options, flags };
    uint64_t status;
    return vive_url_subfile_open((uintptr_t)&io, (const uint8_t *)filename, strlen(filename),
                                 io.child->start, io.child->end, AVERROR(EINVAL), AVERROR_BUG,
                                 &status) ? (int)status : AVERROR_BUG;
}

static int subfile_read(URLContext *h, unsigned char *buf, int size)
{
    SubfileIO io = { .h = h, .child = h->priv_data, .buffer = buf };
    uint64_t status;
    return vive_url_subfile_read((uintptr_t)&io, io.child->pos, io.child->end, size,
                                 AVERROR_EOF, &status) ? (int)status : AVERROR_BUG;
}

static int64_t subfile_seek(URLContext *h, int64_t pos, int whence)
{
    SubfileIO io = { .h = h, .child = h->priv_data };
    uint64_t status;
    av_assert0(vive_url_subfile_seek((uintptr_t)&io, io.child->pos, io.child->start,
                                     io.child->end, pos, whence, AVERROR(EINVAL), AVERROR_BUG, &status));
    return status;
}
