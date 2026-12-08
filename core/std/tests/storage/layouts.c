/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include "vive_byte_layout_envelope.h"

bool vive_last_word(uint64_t, uint64_t, uint64_t *);
bool vive_last_i64(int64_t, int64_t, int64_t *);
bool vive_affine_slot_count(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_byte_rows_within(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static uint64_t cases, refused;

static void check(uint64_t offset, uint64_t capacity, uint64_t width, uint64_t count, int64_t stride)
{
    __int128 first = offset;
    __int128 last = first + (__int128)(count - 1) * stride;
    bool expected = !count || !width || (first + width <= capacity && last >= 0 && last + width <= capacity);
    uint64_t valid, displacement;
    int64_t signed_step;
    assert(vive_last_word(count, (uint64_t)stride, &displacement));
    assert(vive_last_i64((int64_t)count, stride, &signed_step));
    assert(displacement == (uint64_t)(last - first) && (uint64_t)signed_step == displacement);
    assert(vive_byte_rows_within(offset, capacity, width, count, (uint64_t)stride, &valid));
    assert(valid == expected);
    uint64_t slots;
    bool fits = !count || (width && last >= 0 && last <= UINT64_MAX);
    assert(vive_affine_slot_count(offset, count, (uint64_t)stride, width, &slots) == fits);
    if (fits && count <= 32) {
        uint64_t seen = 0, previous = 0;
        for (uint64_t i = 0; i < count; i++) {
            uint64_t slot = (uint64_t)(first + (__int128)i * stride) / width;
            seen += !i || slot != previous;
            previous = slot;
        }
        assert(slots == seen);
    }
    cases++;
    refused += !valid;
}

static void layouts(void)
{
    int64_t shape[] = {2, 3, 0}, pitch[] = {16, -4, 0};
    uint64_t first, span;
    assert(vive_byte_layout_envelope(2, shape, 2, pitch, 2, &first, &span) && first == 8 && span == 26);
    assert(vive_byte_layout_envelope(2, NULL, 0, NULL, 0, &first, &span) && !first && span == 2);
    assert(!vive_byte_layout_envelope(0, shape, 2, pitch, 1, &first, &span));
    pitch[0] = INT64_MIN;
    assert(vive_byte_layout_envelope(1, shape, 1, pitch, 1, &first, &span));
    assert(first == (UINT64_C(1) << 63) && span == first + 1);
    shape[0] = 3;
    assert(!vive_byte_layout_envelope(1, shape, 2, pitch, 2, &first, &span));
    assert(vive_byte_layout_envelope(1, shape, 3, pitch, 3, &first, &span) && !first && !span);
    shape[2] = -1;
    assert(!vive_byte_layout_envelope(0, shape, 3, pitch, 3, &first, &span));
}

int main(void)
{
    layouts();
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
