/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "qtrle_vive.h"

/* The generated key packet comes from the Python pixel fixture. Put every prefix
 * in an exact allocation so ASan sees reads beyond the actual packet or plane. */
int main(int argc, char **argv)
{
    if (argc != 5)
        return 2;
    int depth = atoi(argv[1]), width = atoi(argv[2]), height = atoi(argv[3]), row = atoi(argv[4]);
    uint8_t key[1024];
    size_t size = fread(key, 1, sizeof(key), stdin);
    if (size < 8 || size == sizeof(key))
        return 3;
    int pitch = row + 7, span = (height - 1) * pitch + row;
    uint32_t state = 0x4096;
    for (size_t i = 0; i < size + 513; ++i) {
        size_t n = i < size ? i : size;
        uint8_t *src = malloc(n ? n : 1), *dst = malloc(span);
        if (!src || !dst)
            abort();
        memcpy(src, key, n);
        if (n >= 4 && i < size) {
            src[2] = (uint8_t)(n >> 8);
            src[3] = (uint8_t)n;
        }
        if (i > size) {
            state = state * 1664525U + 1013904223U;
            src[6 + state % (size - 6)] ^= 1U << ((i - size) % 8);
        }
        memset(dst, 0xb5, span);
        uint64_t out = UINT64_MAX;
        int ok = vive_qtrle_depth(src, n, dst, span, width, height, pitch, i & 1,
                                  depth, (i >> 1) & 1, &out);
        if (!ok && out != UINT64_MAX)
            return 4;
        for (int at = 0; at < span; ++at)
            if ((!ok || at % pitch >= row) && dst[at] != 0xb5)
                return 5;
        free(dst);
        free(src);
    }
    return 0;
}
