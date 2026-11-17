/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdio.h>
#include "libavutil/common.h"
#include "libavutil/mem.h"
#include "libavutil/murmur3.h"

int main(void)
{
    struct AVMurMur3 *ctx = av_murmur3_alloc();
    const uint64_t seeds[] = {0, 1, UINT64_MAX, UINT64_C(0x725acc55daddca55)};
    uint8_t input[257], result[16];
    if (!ctx)
        return 1;
    for (unsigned i = 0; i < sizeof(input); i++)
        input[i] = i * 11 + i / 7;
    for (unsigned seed = 0; seed < FF_ARRAY_ELEMS(seeds); seed++) {
        for (size_t length = 0; length <= sizeof(input); length++) {
            for (size_t split = 0; split <= length; split++) {
                av_murmur3_init_seeded(ctx, seeds[seed]);
                av_murmur3_update(ctx, input, split);
                av_murmur3_update(ctx, NULL, 0);
                av_murmur3_update(ctx, input + split, length - split);
                av_murmur3_final(ctx, result);
                fwrite(result, 1, sizeof(result), stdout);
            }
            av_murmur3_init(ctx);
            av_murmur3_update(ctx, input, length);
            av_murmur3_final(ctx, result);
            fwrite(result, 1, sizeof(result), stdout);
        }
    }
    av_free(ctx);
    return ferror(stdout) != 0;
}
