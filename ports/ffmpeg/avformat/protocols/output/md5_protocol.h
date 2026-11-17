/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_protocol_outputs.h>

typedef struct MD5IO {
    URLContext *h, *out;
    struct MD5Context *c;
    const uint8_t *data;
    size_t size;
    uint8_t text[33];
} MD5IO;

bool ff_vive_url_md5_alloc(uint64_t ref)
{
    MD5IO *io = (MD5IO *)(uintptr_t)ref;
    io->c->md5 = av_md5_alloc();
    return io->c->md5 != NULL;
}

bool ff_vive_url_md5_start(uint64_t ref)
{
    av_md5_init(((MD5IO *)(uintptr_t)ref)->c->md5);
    return true;
}

bool ff_vive_url_md5_update(uint64_t ref)
{
    MD5IO *io = (MD5IO *)(uintptr_t)ref;
    av_md5_update(io->c->md5, io->data, io->size);
    return true;
}

bool ff_vive_url_md5_release(uint64_t ref)
{
    av_freep(&((MD5IO *)(uintptr_t)ref)->c->md5);
    return true;
}

bool ff_vive_url_md5_open(uint64_t ref, uint64_t skip, uint64_t *status)
{
    MD5IO *io = (MD5IO *)(uintptr_t)ref;
    URLContext *h = io->h;
    *status = ffurl_open_whitelist(&io->out, h->filename + skip, AVIO_FLAG_WRITE, &h->interrupt_callback,
                                   NULL, h->protocol_whitelist, h->protocol_blacklist, h);
    return true;
}

bool ff_vive_url_md5_write(uint64_t ref, uint64_t *status)
{
    MD5IO *io = (MD5IO *)(uintptr_t)ref;
    *status = ffurl_write(io->out, io->text, sizeof(io->text));
    return true;
}

bool ff_vive_url_md5_close(uint64_t ref)
{
    ffurl_closep(&((MD5IO *)(uintptr_t)ref)->out);
    return true;
}

bool ff_vive_url_md5_stdout(uint64_t ref, uint64_t *status)
{
    MD5IO *io = (MD5IO *)(uintptr_t)ref;
    *status = fwrite(io->text, 1, sizeof(io->text), stdout) < sizeof(io->text) ? AVERROR(errno) : 0;
    return true;
}

static int md5_open(URLContext *h, const char *name, int flags)
{
    MD5IO io = { .h = h, .c = h->priv_data };
    uint64_t status;
    return vive_url_md5_open((uintptr_t)&io, flags & AVIO_FLAG_WRITE, AVERROR(EINVAL), AVERROR(ENOMEM), &status)
           ? (int)status : AVERROR_BUG;
}

static int md5_write(URLContext *h, const unsigned char *buf, int size)
{
    MD5IO io = { .h = h, .c = h->priv_data, .data = buf, .size = size };
    uint64_t status;
    return vive_url_md5_write((uintptr_t)&io, size, &status) ? (int)status : AVERROR_BUG;
}

static int md5_close(URLContext *h)
{
    MD5IO io = { .h = h, .c = h->priv_data };
    uint8_t digest[16];
    uint64_t status;
    av_md5_final(io.c->md5, digest);
    return vive_url_md5_close((uintptr_t)&io, (const uint8_t *)h->filename, strlen(h->filename),
                              digest, sizeof(digest), io.text, sizeof(io.text), &status) ? (int)status : AVERROR_BUG;
}
