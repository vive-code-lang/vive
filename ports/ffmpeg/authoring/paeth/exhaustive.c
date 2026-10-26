#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

bool vive_paeth_row(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);

int main(void)
{
    for (int corner = 0; corner < 256; ++corner)
        for (int up = 0; up < 256; ++up)
            for (int left = 0; left < 256; ++left) {
                const int target = left + up - corner;
                const int candidates[] = {left, up, corner};
                int closest = left;
                for (int i = 1; i < 3; ++i)
                    if (abs(target - candidates[i]) < abs(target - closest))
                        closest = candidates[i];

                uint8_t row[] = {(uint8_t)(left - corner), 93};
                const uint8_t above[] = {(uint8_t)corner, (uint8_t)up};
                uint64_t written = UINT64_MAX;
                if (!vive_paeth_row(row, 2, above, 2, 1, &written) ||
                    written != 2 || row[0] != left || row[1] != (uint8_t)(93 + closest)) {
                    fprintf(stderr, "row mismatch at left=%d up=%d corner=%d\n", left, up, corner);
                    return 1;
                }
            }
    return 0;
}
