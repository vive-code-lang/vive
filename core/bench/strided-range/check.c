/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

bool vive_byte_rows_within(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static uint64_t cases, refused;

static void check(uint64_t offset, uint64_t capacity, uint64_t width, uint64_t count, int64_t stride)
{
    __int128 first = offset;
    __int128 last = first + (__int128)(count - 1) * stride;
    bool expected = !count || !width || (first + width <= capacity && last >= 0 && last + width <= capacity);
    uint64_t valid;
    assert(vive_byte_rows_within(offset, capacity, width, count, (uint64_t)stride, &valid));
    assert(valid == expected);
    cases++;
    refused += !valid;
}

int main(void)
{
    const uint64_t sizes[] = {0, 1, 2, 7, 16, 31, 32, 1023, 1024, 1025,
                              UINT32_MAX, UINT64_C(1) << 32, UINT64_C(1) << 63, UINT64_MAX};
    const int64_t strides[] = {0, 1, 2, 16, UINT32_MAX, INT64_C(1) << 32, INT64_MAX,
                               INT64_MIN, -INT64_C(4294967296), -16, -2, -1};
    const unsigned n = sizeof(sizes) / sizeof(*sizes);
    for (unsigned start = 0; start < n; start++)
        for (unsigned capacity = 0; capacity < n; capacity++)
            for (unsigned width = 0; width < n; width++)
                for (unsigned count = 0; count < n; count++)
                    for (unsigned step = 0; step < sizeof(strides) / sizeof(*strides); step++)
                        check(sizes[start], sizes[capacity], sizes[width], sizes[count], strides[step]);
    printf("cases=%"PRIu64" refused=%"PRIu64"\n", cases, refused);
}
