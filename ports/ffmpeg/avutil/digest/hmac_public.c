/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the public libavutil API on reused contexts. stdout is part of
 * the differential: it records every output byte, including canaries. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/error.h"
#include "libavutil/hmac.h"
#include "libavutil/mem.h"

#define MAX_DIGEST 64

static void pattern(uint8_t *dst, size_t size, unsigned seed)
{
    for (size_t i = 0; i < size; i++)
        dst[i] = (uint8_t)(seed + i * 37 + i / 7);
}

static void record(int type, int keylen, int length, int mode, const uint8_t *data, size_t size)
{
    printf("%d %d %d %d ", type, keylen, length, mode);
    for (size_t i = 0; i < size; i++)
        printf("%02x", data[i]);
    putchar('\n');
}

static void check_tail(const uint8_t *data, size_t start, size_t size)
{
    for (size_t i = start; i < size; i++)
        assert(data[i] == 0xa5);
}

static void run(enum AVHMACType type, int block, int width)
{
    AVHMAC *ctx = av_hmac_alloc(type);
    assert(ctx);
    const int keys[] = {block + 1, 0, block, 1, block - 1, block * 2 + 11};
    const int lengths[] = {0, 1, block - 1, block, block + 1, block * 2 + 5};
    uint8_t key[280], msg[280], alias[280], output[80], expected[MAX_DIGEST], prior[MAX_DIGEST];
    for (size_t i = 0; i < sizeof(keys) / sizeof(*keys); i++) {
        for (size_t j = 0; j < sizeof(lengths) / sizeof(*lengths); j++) {
            int kn = keys[i], n = lengths[j];
            pattern(key, sizeof(key), i + 91);
            pattern(msg, sizeof(msg), j + 19);
            assert(av_hmac_calc(ctx, msg, n, key, kn, expected, width) == width);
            record(type, kn, n, 0, expected, width);

            av_hmac_init(ctx, key, kn);
            av_hmac_update(ctx, msg, 0);
            unsigned part = n / 3;
            av_hmac_update(ctx, msg, part);
            av_hmac_update(ctx, msg + part, n - part);
            memset(output, 0xa5, sizeof(output));
            assert(av_hmac_final(ctx, output + 3, width - 1) == AVERROR(EINVAL));
            check_tail(output, 0, sizeof(output));
            assert(av_hmac_final(ctx, output + 3, sizeof(output) - 3) == width);
            assert(!memcmp(expected, output + 3, width));
            check_tail(output, 0, 3);
            check_tail(output, width + 3, sizeof(output));
            record(type, kn, n, 1, output, sizeof(output));

            /* Calc absorbs both input ranges before trying to emit. The
             * context must permit finalization after a short calc result. */
            memset(output, 0xa5, sizeof(output));
            assert(av_hmac_calc(ctx, msg, n, key, kn, output, 0) == AVERROR(EINVAL));
            check_tail(output, 0, sizeof(output));
            assert(av_hmac_final(ctx, output, width) == width && !memcmp(expected, output, width));
            assert(av_hmac_final(ctx, prior, width) == width);
            record(type, kn, n, 2, prior, width);

            for (int offset = 0; offset <= 3; offset += 3) {
                memcpy(alias, key, sizeof(alias));
                assert(av_hmac_calc(ctx, msg, n, alias, kn, alias + offset, width) == width);
                assert(!memcmp(expected, alias + offset, width));
                record(type, kn, n, 3 + offset, alias, sizeof(alias));

                memcpy(alias, msg, sizeof(alias));
                assert(av_hmac_calc(ctx, alias, n, key, kn, alias + offset, width) == width);
                assert(!memcmp(expected, alias + offset, width));
                record(type, kn, n, 4 + offset, alias, sizeof(alias));
            }

            assert(av_hmac_calc(ctx, msg + 1, n, msg, kn, prior, width) == width);
            memcpy(alias, msg, sizeof(alias));
            assert(av_hmac_calc(ctx, alias + 1, n, alias, kn, alias + 2, width) == width);
            assert(!memcmp(prior, alias + 2, width));
            record(type, kn, n, 8, alias, sizeof(alias));
        }
    }
    av_hmac_free(ctx);
}

int main(void)
{
    static const int sizes[] = {16, 20, 28, 32, 48, 64};
    av_hmac_free(NULL);
    assert(!av_hmac_alloc((enum AVHMACType)-1));
    assert(!av_hmac_alloc((enum AVHMACType)6));
    av_max_alloc(1);
    assert(!av_hmac_alloc(AV_HMAC_SHA256));
    av_max_alloc(SIZE_MAX);
    for (int type = 0; type < 6; type++)
        run((enum AVHMACType)type, type < 4 ? 64 : 128, sizes[type]);
    return ferror(stdout) != 0;
}
