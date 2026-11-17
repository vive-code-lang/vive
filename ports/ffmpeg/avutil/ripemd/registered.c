/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/common.h"
#include "libavutil/mem.h"
#include "libavutil/ripemd.h"

int main(void)
{
    struct AVRIPEMD *ctx = av_ripemd_alloc();
    struct AVRIPEMD *copy = av_malloc(av_ripemd_size);
    uint8_t data[2049], output[48];
    const int widths[] = {128, 160, 256, 320};
    const int invalid[] = {-1, 0, 127, 129, 192, 512};
    const unsigned lengths[] = {0, 1, 31, 54, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129, 2049};
    const unsigned chunks[] = {1, 3, 7, 32, 55, 56, 63, 64, 65, 137, 2049};
    if (!ctx || !copy)
        return 1;
    for (unsigned i = 0; i < sizeof(data); i++)
        data[i] = i * 31 + i / 17;
    printf("context %d\n", av_ripemd_size);
    for (unsigned k = 0; k < FF_ARRAY_ELEMS(invalid); k++)
        printf("invalid %d %d\n", invalid[k], av_ripemd_init(ctx, invalid[k]));
    for (unsigned w = 0; w < FF_ARRAY_ELEMS(widths); w++) {
        for (unsigned n = 0; n < FF_ARRAY_ELEMS(lengths); n++) {
            for (unsigned j = 0; j < FF_ARRAY_ELEMS(chunks); j++) {
                if (av_ripemd_init(ctx, widths[w]) < 0)
                    return 2;
                for (unsigned at = 0; at < lengths[n]; at += chunks[j]) {
                    unsigned bytes = FFMIN(chunks[j], lengths[n] - at);
                    av_ripemd_update(ctx, data + at, bytes);
                    av_ripemd_update(ctx, data, 0);
                }
                memcpy(copy, ctx, av_ripemd_size);
                memset(output, 0xa5, sizeof(output));
                av_ripemd_final(ctx, output + 3);
                fwrite(output, 1, sizeof(output), stdout);
                av_ripemd_update(copy, data, 17);
                av_ripemd_final(copy, output + 3);
                fwrite(output, 1, sizeof(output), stdout);
            }
        }
    }
    av_free(copy);
    av_free(ctx);
    return ferror(stdout) != 0;
}
