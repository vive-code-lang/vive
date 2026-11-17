/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_crypto.h>

typedef struct CryptoIO {
    URLContext *h;
    CryptoContext *c;
    const char *uri;
    AVDictionary **options;
    uint8_t final[BLOCKSIZE];
} CryptoIO;

typedef struct CryptoArgument {
    uint8_t **data, *fallback;
    int *size, fallback_size;
} CryptoArgument;

static CryptoArgument crypto_argument(CryptoContext *c, unsigned field)
{
    CryptoArgument a[] = {
        { &c->decrypt_key, c->key, &c->decrypt_keylen, c->keylen },
        { &c->decrypt_iv, c->iv, &c->decrypt_ivlen, c->ivlen },
        { &c->encrypt_key, c->key, &c->encrypt_keylen, c->keylen },
        { &c->encrypt_iv, c->iv, &c->encrypt_ivlen, c->ivlen },
    };
    return a[field];
}

bool ff_vive_crypto_lengths(uint64_t ref, uint64_t field, uint64_t *size, uint64_t *fallback)
{
    CryptoArgument a = crypto_argument(((CryptoIO *)(uintptr_t)ref)->c, field);
    *size = *a.size;
    *fallback = a.fallback_size;
    return true;
}

bool ff_vive_crypto_default(uint64_t ref, uint64_t field)
{
    CryptoArgument a = crypto_argument(((CryptoIO *)(uintptr_t)ref)->c, field);
    *a.data = av_memdup(a.fallback, a.fallback_size);
    if (!*a.data) return false;
    *a.size = a.fallback_size;
    return true;
}

bool ff_vive_crypto_key_notice(uint64_t ref, uint64_t field, uint64_t size)
{
    static const char *const names[] = { "decryption key", "decryption IV", "encryption key", "encryption IV" };
    CryptoIO *io = (CryptoIO *)(uintptr_t)ref;
    if (!size) av_log(io->h, AV_LOG_ERROR, "%s not set\n", names[field]);
    else av_log(io->h, AV_LOG_ERROR, "invalid %s size (%d bytes, block size is %d)\n", names[field], (int)size, BLOCKSIZE);
    return true;
}

bool ff_vive_crypto_open_notice(uint64_t ref, uint64_t nested)
{
    CryptoIO *io = (CryptoIO *)(uintptr_t)ref;
    if (nested) av_log(io->h, AV_LOG_ERROR, "Unable to open resource: %s\n", io->uri + 7);
    else av_log(io->h, AV_LOG_ERROR, "Unsupported url %s\n", io->uri);
    return true;
}

bool ff_vive_crypto_open_child(uint64_t ref, uint64_t off, uint64_t *status)
{
    CryptoIO *io = (CryptoIO *)(uintptr_t)ref;
    URLContext *h = io->h;
    *status = ffurl_open_whitelist(&io->c->hd, io->uri + off, io->c->flags, &h->interrupt_callback,
                                   io->options, h->protocol_whitelist, h->protocol_blacklist, h);
    return true;
}

bool ff_vive_crypto_alloc(uint64_t ref, uint64_t decrypt)
{
    CryptoContext *c = ((CryptoIO *)(uintptr_t)ref)->c;
    struct AVAES **slot = decrypt ? &c->aes_decrypt : &c->aes_encrypt;
    *slot = av_aes_alloc();
    return *slot != NULL;
}

bool ff_vive_crypto_init(uint64_t ref, uint64_t decrypt, uint64_t *status)
{
    CryptoContext *c = ((CryptoIO *)(uintptr_t)ref)->c;
    *status = av_aes_init(decrypt ? c->aes_decrypt : c->aes_encrypt,
                          decrypt ? c->decrypt_key : c->encrypt_key, BLOCKSIZE * 8, decrypt);
    return true;
}

bool ff_vive_crypto_inner_streamed(uint64_t ref, uint64_t *value)
{
    *value = ((CryptoIO *)(uintptr_t)ref)->c->hd->is_streamed;
    return true;
}

bool ff_vive_crypto_streamed(uint64_t ref, uint64_t value)
{
    ((CryptoIO *)(uintptr_t)ref)->h->is_streamed = value;
    return true;
}

bool ff_vive_crypto_read(uint64_t ref, uint8_t *dst, size_t length, uint64_t *actual)
{
    *actual = ffurl_read(((CryptoIO *)(uintptr_t)ref)->c->hd, dst, length);
    return true;
}

bool ff_vive_crypto_decrypt(uint64_t ref, const uint8_t *src, size_t bytes, uint8_t *dst, size_t room)
{
    CryptoContext *c = ((CryptoIO *)(uintptr_t)ref)->c;
    av_aes_crypt(c->aes_decrypt, dst, src, bytes / BLOCKSIZE, c->decrypt_iv, 1);
    return true;
}

bool ff_vive_crypto_reserve(uint64_t ref, uint64_t bytes)
{
    CryptoContext *c = ((CryptoIO *)(uintptr_t)ref)->c;
    av_fast_malloc(&c->write_buf, &c->write_buf_size, bytes);
    return c->write_buf != NULL;
}

bool ff_vive_crypto_encrypt(uint64_t ref, uint64_t at, const uint8_t *src, size_t size)
{
    CryptoContext *c = ((CryptoIO *)(uintptr_t)ref)->c;
    av_aes_crypt(c->aes_encrypt, c->write_buf + at, src, size / BLOCKSIZE, c->encrypt_iv, 0);
    return true;
}

bool ff_vive_crypto_flush(uint64_t ref, uint64_t bytes, uint64_t *status)
{
    CryptoContext *c = ((CryptoIO *)(uintptr_t)ref)->c;
    *status = ffurl_write(c->hd, c->write_buf, bytes);
    return true;
}

bool ff_vive_crypto_final_block(uint64_t ref, const uint8_t *src, size_t size)
{
    CryptoIO *io = (CryptoIO *)(uintptr_t)ref;
    av_aes_crypt(io->c->aes_encrypt, io->final, src, 1, io->c->encrypt_iv, 0);
    return true;
}

bool ff_vive_crypto_flush_final(uint64_t ref, uint64_t *status)
{
    CryptoIO *io = (CryptoIO *)(uintptr_t)ref;
    *status = ffurl_write(io->c->hd, io->final, BLOCKSIZE);
    return true;
}

bool ff_vive_crypto_close_resources(uint64_t ref)
{
    CryptoContext *c = ((CryptoIO *)(uintptr_t)ref)->c;
    ffurl_closep(&c->hd);
    av_freep(&c->aes_decrypt);
    av_freep(&c->aes_encrypt);
    av_freep(&c->write_buf);
    return true;
}

bool ff_vive_crypto_clear_eof(uint64_t ref)
{
    ((CryptoIO *)(uintptr_t)ref)->c->eof = 0;
    return true;
}

bool ff_vive_crypto_reset_buffers(uint64_t ref)
{
    CryptoContext *c = ((CryptoIO *)(uintptr_t)ref)->c;
    c->indata = c->indata_used = c->outdata = 0;
    c->outptr = c->outbuffer;
    return true;
}

bool ff_vive_crypto_position(uint64_t ref, uint64_t pos)
{
    ((CryptoIO *)(uintptr_t)ref)->c->position = (int64_t)pos;
    return true;
}

bool ff_vive_crypto_seek(uint64_t ref, uint64_t pos, uint64_t whence, uint64_t *actual)
{
    *actual = ffurl_seek(((CryptoIO *)(uintptr_t)ref)->c->hd, (int64_t)pos, whence);
    return true;
}

bool ff_vive_crypto_seek_notice(uint64_t ref, uint64_t kind, uint64_t argument, uint64_t result)
{
    CryptoIO *io = (CryptoIO *)(uintptr_t)ref;
    switch (kind) {
    case 0: av_log(io->h, AV_LOG_ERROR, "Crypto: seek not supported for write\r\n"); break;
    case 1: av_log(io->h, AV_LOG_ERROR, "Crypto: seek_end - can't get file size (pos=%"PRId64")\r\n", (int64_t)argument); break;
    case 2: av_log(io->h, AV_LOG_ERROR, "Crypto: no support for seek where 'whence' is %d\r\n", (int)argument); break;
    case 3: av_log(io->h, AV_LOG_ERROR, "Crypto: nested protocol no support for seek or seek failed\n"); break;
    case 4: av_log(io->h, AV_LOG_ERROR, "Crypto: discard read did not get all the bytes (%d remain) - read returned (%d)-%s\n",
                   (int)argument, (int)result, av_err2str((int)result)); break;
    }
    return true;
}

static int crypto_open2(URLContext *h, const char *uri, int flags, AVDictionary **options)
{
    CryptoIO io = { .h = h, .c = h->priv_data, .uri = uri, .options = options };
    uint64_t status;
    io.c->flags = flags;
    return vive_url_crypto_open((uintptr_t)&io, (const uint8_t *)uri, strlen(uri), flags,
                                AVERROR(EINVAL), AVERROR(ENOMEM), &status) ? (int)status : AVERROR_BUG;
}

static int crypto_read(URLContext *h, uint8_t *dst, int size)
{
    CryptoIO io = { .h = h, .c = h->priv_data };
    CryptoContext *c = io.c;
    uint64_t status, have, used, start, left, pos, eof;
    size_t cursor = c->outptr ? (size_t)(c->outptr - c->outbuffer) : 0;
    if (!vive_url_crypto_read((uintptr_t)&io, c->inbuffer, sizeof(c->inbuffer), c->outbuffer, sizeof(c->outbuffer),
                              dst, size, c->indata, c->indata_used, cursor, c->outdata, c->position, c->eof,
                              AVERROR_EOF, &status, &have, &used, &start, &left, &pos, &eof)) return AVERROR_BUG;
    c->indata = have;
    c->indata_used = used;
    c->outptr = c->outbuffer + start;
    c->outdata = (int)left;
    c->position = (int64_t)pos;
    c->eof = eof;
    return (int)status;
}

bool ff_vive_crypto_discard(uint64_t ref, uint64_t count, uint64_t *got)
{
    uint8_t discarded[2 * BLOCKSIZE];
    *got = crypto_read(((CryptoIO *)(uintptr_t)ref)->h, discarded, count);
    return true;
}

static int64_t crypto_seek(URLContext *h, int64_t pos, int whence)
{
    CryptoIO io = { .h = h, .c = h->priv_data };
    uint64_t status;
    return vive_url_crypto_seek((uintptr_t)&io, io.c->position, io.c->flags, pos, whence, AVERROR(EINVAL),
                                AVERROR(ESPIPE), io.c->iv, io.c->ivlen, io.c->decrypt_iv, io.c->decrypt_ivlen,
                                &status) ? (int64_t)status : AVERROR_BUG;
}

static int crypto_write(URLContext *h, const uint8_t *src, int size)
{
    CryptoIO io = { .h = h, .c = h->priv_data };
    uint64_t status, pending;
    if (!vive_url_crypto_write((uintptr_t)&io, src, size, io.c->pad, BLOCKSIZE, io.c->pad_len,
                               AVERROR(ENOMEM), &status, &pending)) return AVERROR_BUG;
    io.c->pad_len = pending;
    return (int)status;
}

static int crypto_close(URLContext *h)
{
    CryptoIO io = { .h = h, .c = h->priv_data };
    uint64_t status;
    return vive_url_crypto_close((uintptr_t)&io, io.c->pad, BLOCKSIZE, io.c->aes_encrypt != NULL,
                                 io.c->pad_len, &status) ? (int)status : AVERROR_BUG;
}
