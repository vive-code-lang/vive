/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/camellia.h"
#include "libavutil/mem.h"

static void fill(uint8_t *arena, unsigned seed)
{
    for (int i = 0; i < 1024; ++i) {
        seed = 1664525U * seed + 1013904223U;
        arena[i] = seed >> 24;
    }
}

int main(void)
{
    uint8_t *arena = av_malloc(1024);
    struct AVCAMELLIA *ctx = (void *)(arena + 128);
    struct AVCAMELLIA *allocated = av_camellia_alloc();
    if (!allocated)
        return 1;
    fwrite(allocated, 1, av_camellia_size, stdout);
    av_free(allocated);

    unsigned cases = 0;
    const int widths[] = {128, 192, 256};
    for (int w = 0; w < 3; w++) {
        int bits = widths[w];
        /* Include keys straddling the key_bits field that init writes first. */
        for (int key = 96; key <= 440; key++) {
            fill(arena, 271 + key);
            int status = av_camellia_init(ctx, arena + key, bits);
            fwrite(&status, sizeof(status), 1, stdout);
            fwrite(arena, 1, 1024, stdout);
            cases++;
        }
        fill(arena, 4597);
        av_camellia_init(ctx, arena + 512, 256);
        av_camellia_init(ctx, arena + 608, bits);
        av_camellia_crypt(ctx, arena + 896, arena + 768, 2, NULL, 0);
        fwrite(arena, 1, 1024, stdout);
        cases++;

        const int layouts[][3] = {
            {512, 640, -1}, {512, 640, 800}, {512, 512, -1}, {512, 512, 800},
            {512, 513, 800}, {512, 511, 800}, {512, 519, -1}, {512, 504, -1},
            {136, 640, 800}, {512, 160, 800}, {512, 640, 158}, {392, 384, 760},
            {512, 640, 512}, {512, 640, 648}, {512, 516, 520}, {512, 516, 495}
        };
        for (int mode = 0; mode < 2; mode++)
            for (int n = 0; n <= 5; n++)
                for (unsigned l = 0; l < sizeof(layouts) / sizeof(layouts[0]); l++) {
                    int src = layouts[l][0], dst = layouts[l][1], iv = layouts[l][2];
                    int copy_from = mode ? src : dst;
                    /* Upstream copies one block to the IV with memcpy. */
                    if (iv >= 0 && iv + 16 > copy_from && iv < copy_from + n * 16)
                        continue;
                    fill(arena, 19237 + n * 17 + l);
                    av_camellia_init(ctx, arena + 896, bits);
                    av_camellia_crypt(ctx, arena + dst, arena + src, n,
                                      iv < 0 ? NULL : arena + iv, mode ? -1 : 0);
                    fwrite(arena, 1, 1024, stdout);
                    cases++;
                }
    }

    const int invalid[] = {-1, 0, 1, 127, 129, 191, 193, 255, 257};
    for (unsigned i = 0; i < sizeof(invalid) / sizeof(invalid[0]); i++) {
        fill(arena, i + 1);
        int status = av_camellia_init(ctx, NULL, invalid[i]);
        fwrite(&status, sizeof(status), 1, stdout);
        fwrite(arena, 1, 1024, stdout);
        cases++;
    }
    av_camellia_crypt(NULL, NULL, NULL, 0, NULL, 0);
    av_free(arena);
    fprintf(stderr, "%u public Camellia cases\n", cases);
    return 0;
}
