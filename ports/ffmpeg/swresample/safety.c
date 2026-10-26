/* Build the actual generated export with ASan/UBSan. Any request for Vive
 * backing storage aborts this process, including on the successful call. */
#include <assert.h>
#include <stdlib.h>
#include <string.h>
#include "vive_swr.h"

int main(void)
{
    uint8_t src[8] = {1, 0, 2, 0, 3, 0, 4, 0}, bank[4] = {255, 127, 0, 0};
    uint8_t dst[8], untouched[8], original[8];
    uint64_t used, phase, fraction;
    memset(untouched, 0xa5, sizeof untouched);
    memcpy(original, src, sizeof src);
    for (int test = 0; test < 6; ++test) {
        size_t ns = sizeof src, nb = sizeof bank, nd = sizeof dst;
        uint8_t *output = dst;
        uint64_t step = 1, den = 1, *next = &phase;
        switch (test) {
        case 0: --ns; break;
        case 1: nb = 1; break;
        case 2: --nd; break;
        case 3: den = 0; break;
        case 4: output = src; break;
        case 5: next = &used; break;
        }
        memcpy(dst, untouched, sizeof dst);
        used = phase = fraction = 0x3456;
        assert(!vive_swr_fir_s16(src, ns, bank, nb, output, nd, 4, 1, 1, 1, 0, 0, den, step, 0, 0, 0,
                                &used, next, &fraction));
        assert(!memcmp(dst, untouched, sizeof dst) && !memcmp(src, original, sizeof src));
        assert(used == 0x3456 && phase == 0x3456 && fraction == 0x3456);
    }
    /* The last tap fits but advancing the host cursor six samples would not. */
    assert(!vive_swr_fir_s16(src, 8, bank, 4, dst, 8, 1, 1, 1, 1, 0, 0, 1, 6, 0, 0, 0, &used, &phase, &fraction));
    assert(!memcmp(dst, untouched, sizeof dst));
    assert(vive_swr_fir_s16(src, 8, bank, 4, dst, 8, 4, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, &used, &phase, &fraction));
    assert(used == 4 && !phase && !fraction && !memcmp(src, dst, sizeof src));
    assert(vive_swr_fir_s16(NULL, 0, NULL, 0, NULL, 0, 0, 1, 1, 2, 1, 7, 8, 1, 0, 0, 0, &used, &phase, &fraction));
    assert(!used && phase == 1 && fraction == 7);
    uint64_t produced = 0x3456;
    memcpy(dst, untouched, sizeof dst);
    assert(!vive_swr_point(src, 8, dst, 7, 4, 4, 2, 0, 0, 1, 1, &produced, &used, &phase, &fraction));
    assert(!memcmp(dst, untouched, sizeof dst) && produced == 0x3456);
    assert(!vive_swr_point(src, 8, dst, 8, 4, 4, 2, 3, 0, 1, 1, &produced, &used, &phase, &fraction));
    assert(!memcmp(dst, untouched, sizeof dst));
    assert(vive_swr_point(src, 8, dst, 8, 4, 4, 2, 0, 0, 1, 1, &produced, &used, &phase, &fraction));
    assert(produced == 4 && used == 4 && !memcmp(src, dst, sizeof src));
    assert(!vive_swr_fir_integer(src, 8, bank, 4, dst, 8, 1, 1, INT32_MAX, INT32_MAX, 0, 0, 1, 1, 0, 1, 0, 4, 0,
                                 &used, &phase, &fraction));
}
