/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Link this public client against each FFmpeg build. Keep the entire padded
 * buffer and the remaining lengths, including on partial failure. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/lzo.h"

static void decode(const uint8_t *data, int len, int room, int in_place)
{
    const size_t input_size = (len > 0 ? len : 0) + AV_LZO_INPUT_PADDING;
    const size_t output_size = (room > 0 ? room : 0) + AV_LZO_OUTPUT_PADDING;
    const size_t at = in_place ? 4 : output_size + 8;
    const size_t extent = at + input_size > output_size ? at + input_size : output_size;
    uint8_t *bank = malloc(extent);
    memset(bank, 0xcc, extent);
    for (size_t i = 0; i < input_size; i++)
        bank[at + i] = len > 0 && i < (size_t)len ? data[i] : (uint8_t)(3 * i + 9);
    int rc = av_lzo1x_decode(bank, &room, bank + at, &len);
    int result[] = { rc, len, room };
    fwrite(result, sizeof(result), 1, stdout);
    fwrite(bank, extent, 1, stdout);
    free(bank);
}

static void short_streams(void)
{
    const uint8_t end[] = { 17, 0, 0 };
    const uint8_t bad_end[] = { 18, 0, 0, 18, 0, 0 };
    /* The first match repeats 'e', then two trailing literals lead to a
     * two-byte back reference and the normal end marker. */
    const uint8_t run[] = { 22, 'a', 'b', 'c', 'd', 'e', 98, 0, 'X', 'Y', 0, 0, 17, 0, 0 };
    const uint8_t bad_back[] = { 19, 'A', 'B', 93, 255, 9, 8, 7 };
    const uint8_t *cases[] = { end, bad_end, run, bad_back };
    const int lengths[] = { sizeof(end), sizeof(bad_end), sizeof(run), sizeof(bad_back) };
    for (int i = 0; i < 4; i++)
        for (int len = -1; len <= lengths[i]; len++)
            for (int room = -1; room < 20; room++)
                decode(cases[i], len, room, i == 2);
}

/* An initial extended literal run seeds the two long-distance match classes.
 * Both base distances plus a short post-literal match reach real history. */
static void long_distances(void)
{
    enum { N = 35000 };
    uint8_t src[N + 256];
    int at = 0, extension = N - 18;
    src[at++] = 0;
    while (extension > 255) {
        src[at++] = 0;
        extension -= 255;
    }
    src[at++] = extension;
    for (int i = 0; i < N; i++) src[at++] = (uint8_t)(i * 31 + (i >> 8));
    const uint8_t tokens[] = {
        4, 0,                /* short match immediately following literals */
        35, 7, 1, 1, 2, 3,  /* medium distance plus three trailing literals */
        17, 4, 0,            /* distance 16385 */
        25, 0, 0,            /* distance 32768 */
        32, 0, 2, 8, 0,      /* extended match length */
        17, 0, 0             /* end */
    };
    memcpy(src + at, tokens, sizeof(tokens));
    decode(src, at + sizeof(tokens), N + 350, 0);
    decode(src, at + sizeof(tokens), N + 1, 0);
    decode(src, at + 4, N + 350, 0);
}

int main(void)
{
    short_streams();
    long_distances();
    return ferror(stdout);
}
