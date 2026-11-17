/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the original registered decoder's static readers with the Surface adapter. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/jpeglsdec.c"
#include "jpegls_golomb_adapter.h"
#define ls_get_code_regular checked_regular
#define ls_get_code_runterm checked_interrupt
#include "jls_entropy_adapter.h"
#undef ls_get_code_regular
#undef ls_get_code_runterm

static uint32_t seed = 112358;
static unsigned sample(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

int main(void)
{
    enum { count = 240000, bytes = 48 };
    uint8_t data[bytes + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    for (int i = 0; i < count; i++) {
        int end = sample() % (8 * bytes + 1);
        int pos = sample() % (end + 9);
        int width = sample() % 32, limit = 1 + sample() % 65, esc = sample() % 17;
        int ri = i & 1, run = i % 3 != 0, q = run ? 365 + ri : 3;
        GetBitContext ref, got;
        JLSState original = {0}, selected;
        memset(data, 0, sizeof(data));
        for (int j = 0; j < (end + 7) / 8; j++) {
            unsigned u = sample();
            data[j] = i % 7 == 0 ? 0 : i % 7 == 1 ? 255 : i % 7 == 2 ? (u & (u >> 8) & (u >> 16)) : u;
        }
        if (init_get_bits(&ref, data, end) < 0)
            return 1;
        skip_bits_long(&ref, pos);
        got = ref;
        int a = get_ur_golomb_jpegls(&ref, width, limit, esc);
        int b = jls_read_code(&got, width, limit, esc);
        if (a != b || get_bits_count(&ref) != get_bits_count(&got)) {
            fprintf(stderr, "code %d, size %d, pos %d, k %d, limit %d, escape %d: stock %d/%d, checked %d/%d\n",
                    i, end, pos, width, limit, esc, a, get_bits_count(&ref), b, get_bits_count(&got));
            return 1;
        }

        int n = 1 + sample() % 255;
        original.N[q] = n;
        original.A[q] = (i % 9 == 0) ? 2 : sample() % 65536;
        original.B[q] = run ? sample() % (n + 1) : -(int)(sample() % n);
        if (!run) original.C[q] = (int)(sample() % 256) - 128;
        original.near = sample() % 17;
        original.twonear = 2 * original.near + 1;
        original.reset = i & 2 ? n : 256;
        original.limit = 20 + sample() % 23;
        original.qbpp = 2 + sample() % 15;
        selected = original;
        init_get_bits(&ref, data, end);
        skip_bits_long(&ref, pos);
        got = ref;
        int extra = sample() % 16;
        a = run ? ls_get_code_runterm(&ref, &original, ri, extra) : ls_get_code_regular(&ref, &original, q);
        b = run ? checked_interrupt(&got, &selected, ri, extra) : checked_regular(&got, &selected, q);
        if (a != b || get_bits_count(&ref) != get_bits_count(&got) || memcmp(&original,&selected,sizeof(original))) {
            fprintf(stderr, "context %d, type %d: stock %d/%d (%d,%d,%d), checked %d/%d (%d,%d,%d)\n",
                    i, run ? ri : -1, a,get_bits_count(&ref),original.A[q],original.B[q],original.N[q],
                    b,get_bits_count(&got),selected.A[q],selected.B[q],selected.N[q]);
            return 1;
        }
    }
    printf("%d code/cursor comparisons and %d full context comparisons\n", count, count);
    return 0;
}
