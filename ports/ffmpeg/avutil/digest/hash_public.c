/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/common.h"
#include "libavutil/hash.h"
#include "libavutil/mem.h"

typedef void (*Final)(struct AVHashContext *, uint8_t *, int);

static void word(int value)
{
    fwrite(&value, sizeof(value), 1, stdout);
}

int main(void)
{
    uint8_t data[513], output[160];
    const int lengths[] = {0, 1, 15, 63, 64, 65, 127, 128, 129, 511, 513};
    const Final formats[] = {av_hash_final_bin, av_hash_final_hex, av_hash_final_b64};
    for (size_t i = 0; i < sizeof(data); i++)
        data[i] = i * 53 + 7;
    for (int id = 0; av_hash_names(id); id++) {
        const char *name = av_hash_names(id);
        char mixed[32] = {0};
        for (size_t i = 0; name[i]; i++)
            mixed[i] = ((i & 1) && name[i] >= 'A' && name[i] <= 'Z') ? name[i] + 32 : name[i];
        struct AVHashContext *ctx;
        if (av_hash_alloc(&ctx, mixed) < 0)
            return 1;
        fputs(av_hash_get_name(ctx), stdout);
        word(av_hash_get_size(ctx));
        for (unsigned n = 0; n < FF_ARRAY_ELEMS(lengths); n++) {
            for (unsigned mode = 0; mode < FF_ARRAY_ELEMS(formats); mode++) {
                for (int size = mode == 2; size <= 2 * AV_HASH_MAX_SIZE + 3; size++) {
                    memset(output, 0xa5, sizeof(output));
                    av_hash_init(ctx);
                    av_hash_update(ctx, NULL, 0);
                    av_hash_update(ctx, data, lengths[n] / 3);
                    av_hash_update(ctx, data + lengths[n] / 3, lengths[n] - lengths[n] / 3);
                    formats[mode](ctx, output + 4, size);
                    fwrite(output, sizeof(output), 1, stdout);
                }
            }
        }
        av_hash_freep(&ctx);
        word(ctx == NULL);
        av_hash_freep(&ctx);
    }
    word(av_hash_names(-1) == NULL);
    word(av_hash_names(INT_MAX) == NULL);
    const char *invalid[] = {"", "SHA", "sha512/12", "MD5x", "long unsupported hash algorithm"};
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(invalid); i++) {
        struct AVHashContext *ctx = (void *)(uintptr_t)1;
        word(av_hash_alloc(&ctx, invalid[i]));
        word(ctx == NULL);
    }
    av_max_alloc(1);
    struct AVHashContext *ctx = (void *)(uintptr_t)1;
    word(av_hash_alloc(&ctx, "sHa256"));
    word(ctx == NULL);
    av_max_alloc(SIZE_MAX);
    return ferror(stdout) != 0;
}
