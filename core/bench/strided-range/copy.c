/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_rows_readable(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_copy_rows(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

static unsigned check(unsigned first, unsigned left, unsigned after, unsigned right,
                      unsigned width, unsigned rows, int pitch, unsigned capacity)
{
    uint8_t prefix[8], suffix[8], output[32], want[32];
    for (unsigned i = 0; i < sizeof(prefix); i++) {
        prefix[i] = 11 + i * 3;
        suffix[i] = 173 + i * 7;
    }
    memset(output, 0xa5, sizeof(output));
    memset(want, 0xa5, sizeof(want));
    bool readable = !width || !rows || !right || after >= left;
    for (unsigned y = 0; y < rows && readable; y++) {
        int at = (int)first + y * (int64_t)pitch;
        for (unsigned x = 0; x < width; x++) {
            int pos = at + (int)x;
            if (pos >= 0 && (unsigned)pos < left)
                want[y * width + x] = prefix[pos];
            else if (pos >= 0 && (unsigned)pos >= after && (unsigned)pos - after < right)
                want[y * width + x] = suffix[pos - after];
            else {
                readable = false;
                break;
            }
        }
    }
    assert(vive_rows_readable(first, left, after, right, width, rows, pitch) == readable);
    bool fits = readable && width * rows <= capacity;
    uint64_t written = UINT64_MAX;
    assert(vive_copy_rows(prefix, left, suffix, right, output, capacity, first, pitch,
                          width, rows, after, &written) == fits);
    assert(written == (fits ? width * rows : UINT64_MAX));
    if (!fits) memset(want, 0xa5, sizeof(want));
    assert(!memcmp(output, want, sizeof(want)));
    return fits;
}

int main(void)
{
    unsigned cases = 0, fits = 0;
    for (unsigned left = 0; left <= 8; left += 2)
        for (unsigned right = 0; right <= 8; right += 2)
            for (unsigned after = 0; after <= 12; after += 3)
                for (unsigned width = 0; width <= 4; width++)
                    for (unsigned rows = 0; rows <= 4; rows++)
                        for (unsigned first = 0; first <= 20; first += 2)
                            for (int pitch = -6; pitch <= 6; pitch += 2) {
                                unsigned capacity = cases % 3 ? sizeof(uint8_t[32]) : width * rows / 2;
                                fits += check(first, left, after, right, width, rows, pitch, capacity);
                                cases++;
                            }
    assert(!vive_rows_readable(0, 2, UINT64_MAX, 1, 1, 1, 1));
    assert(!vive_rows_readable(0, 4, 0, 0, 2, UINT64_MAX, UINT64_MAX));
    assert(vive_rows_readable(UINT64_MAX, 0, UINT64_MAX, 8, 0, 3, -1));
    const uint64_t far = UINT64_C(1) << 63;
    const uint8_t left = 11, right = 173;
    uint8_t out[2] = {0xa5, 0xa5};
    uint64_t written = UINT64_MAX;
    assert(vive_rows_readable(0, 2, 3, 1, 1, 1, far));
    assert(!vive_copy_rows(&left, 1, &right, 1, out, 2, far + 1, far, 1, 2, far + 1, &written));
    assert(written == UINT64_MAX && out[0] == 0xa5 && out[1] == 0xa5);
    assert(vive_copy_rows(&left, 1, &right, 1, out, 2, far, far, 1, 2, far, &written));
    assert(written == 2 && out[0] == right && out[1] == left);
    printf("%u row layouts, %u copies and %u unchanged refusals\n", cases, fits, cases - fits);
}
