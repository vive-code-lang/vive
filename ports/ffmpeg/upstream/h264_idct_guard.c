/* Exercise the last address of real heap allocations under ASan/UBSan. */
#include "h264_idct.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

void ff_h264_idct_add_8_c(uint8_t *, int16_t *, int);
void ff_h264_idct_dc_add_8_c(uint8_t *, int16_t *, int);

int main(void)
{
    int cases = 0;
    for (int s = -33; s <= 33; ++s) {
        size_t n = 3 * abs(s) + 4, start = s < 0 ? n - 4 : 0;
        for (int dc = 0; dc <= 1; ++dc) {
            uint8_t *raw = malloc(n + 1), *pixels = raw + 1, *control = malloc(n);
            uint8_t *storage = malloc(33), *block = storage + 1;
            int16_t coeffs[16];
            uint64_t written = 0;
            for (size_t i = 0; i < n; ++i)
                pixels[i] = control[i] = (uint8_t)(73 * i + 19);
            for (int i = 0; i < 16; ++i)
                coeffs[i] = (int16_t)(i * 4913 - 32767);
            memcpy(block, coeffs, 32);
            (dc ? ff_h264_idct_dc_add_8_c : ff_h264_idct_add_8_c)(control + start, coeffs, s);
            assert((dc ? vive_h264_idct_dc_add : vive_h264_idct_add)(pixels, n, block, 32, s, &written));
            assert(written == 16 && !memcmp(pixels, control, n) && !memcmp(block, coeffs, 32));
            free(storage);
            free(control);
            free(raw);
            ++cases;
        }
    }
    return cases != 134;
}
