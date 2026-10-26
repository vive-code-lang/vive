#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

static int paeth_predictor(int left, int up, int corner)
{
    int p = left + up - corner;
    int dl = abs(p - left);
    int du = abs(p - up);
    int dc = abs(p - corner);

    if (dl <= du && dl <= dc)
        return left;
    return du <= dc ? up : corner;
}

bool vive_paeth_row(uint8_t *row, size_t row_length, const uint8_t *above,
                    size_t above_length, uint64_t bpp, uint64_t *written)
{
    if (row_length != above_length || bpp < 1 || bpp > 8)
        return false;

    size_t stride = (size_t)bpp;
    for (size_t i = 0; i < row_length; ++i) {
        int left = i >= stride ? row[i - stride] : 0;
        int corner = i >= stride ? above[i - stride] : 0;
        int prediction = paeth_predictor(left, above[i], corner);
        row[i] = (uint8_t)(row[i] + prediction);
    }
    *written = row_length;
    return true;
}
