/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Drive the actual framework callbacks with deterministic short and failed
 * transport operations independently of TLS record sizes. */
#include <stdio.h>
#include "config.h"
#include "libavformat/tls_securetransport.c"

#if CONFIG_LIBVIVE_URL_APPLE_TLS
#define READ_CALLBACK apple_read
#define WRITE_CALLBACK apple_write
#else
#define READ_CALLBACK tls_read_cb
#define WRITE_CALLBACK tls_write_cb
#endif

static int response;

int ffurl_read2(void *h, unsigned char *dst, int size) { return response; }
int ffurl_write2(void *h, const unsigned char *src, int size) { return response; }

int main(void)
{
    static const int results[] = {
        AVERROR(ENOENT), AVERROR(ECONNRESET), AVERROR(EAGAIN), AVERROR(EINTR),
        AVERROR(EIO), AVERROR_EOF, 0, 1, 3, 7, 16, 32, 4096
    };
    static const unsigned requested[] = { 0, 1, 7, 16, 32, 257, 16384 };
    TLSContext c = { 0 };
    URLContext h = { .priv_data = &c };
    uint8_t data[1] = { 0 };
    for (int writing = 0; writing < 2; ++writing)
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(requested); ++i)
            for (unsigned j = 0; j < FF_ARRAY_ELEMS(results); ++j) {
                response = results[j];
                size_t size = requested[i];
                if (response > 0 && (unsigned)response > size) continue;
                c.lastErr = 3141;
                OSStatus status = writing ? WRITE_CALLBACK(&h, data, &size)
                                          : READ_CALLBACK(&h, data, &size);
                printf("%d %u %d %d %zu %d\n", writing, requested[i], response,
                       (int)status, size, c.lastErr);
            }
    return 0;
}
