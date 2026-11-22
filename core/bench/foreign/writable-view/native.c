#include <assert.h>
#include <stdint.h>
#include <string.h>
#include "writes.h"

static uint8_t *expected_dst;
static size_t expected_len;
static unsigned calls;

bool ff_fill(uint8_t *dst, size_t length, uint64_t fail, uint64_t *count) {
    assert(dst == expected_dst && length == expected_len);
    ++calls;
    size_t written = fail && length > 1 ? 1 : length;
    if (written) memset(dst, 0x73, written);
    *count = written;
    return !fail;
}

bool ff_move_byte(uint8_t *dst, size_t dst_len, const uint8_t *src, size_t src_len) {
    ++calls;
    if (!dst_len || !src_len) return false;
    dst[dst_len - 1] = src[0];
    return true;
}

bool ff_zero(uint8_t *dst, size_t length) {
    if (length) memset(dst, 0, length);
    return true;
}

int main(void) {
    uint8_t data[12], expected[sizeof data];
    const uint64_t sentinel = UINT64_MAX;
    uint64_t out = sentinel;

    for (size_t at = 0; at <= sizeof data + 1; ++at) {
        for (size_t n = 0; n <= sizeof data + 1; ++n) {
            for (unsigned fail = 0; fail <= 1; ++fail) {
                bool fits = at <= sizeof data && n <= sizeof data - at;
                memset(data, 0xa5, sizeof data);
                memcpy(expected, data, sizeof data);
                expected_dst = fits && n ? data + at : data;
                expected_len = n;
                if (fits && n) memset(expected + at, 0x73, fail ? 1 : n);
                unsigned before = calls;
                out = sentinel;
                assert(vive_window(data, sizeof data, at, n, fail, &out) == (fits && !fail));
                assert(calls == before + fits && out == (fits && !fail ? n : sentinel));
                assert(!memcmp(data, expected, sizeof data));
            }
        }
    }

    expected_dst = data;
    expected_len = sizeof data;
    assert(vive_observed(data, sizeof data, 1, &out) && out == 0x73);
    expected_dst = NULL;
    expected_len = 0;
    assert(vive_window(NULL, 0, 0, 0, 0, &out) && out == 0);

    unsigned before = calls;
    assert(!vive_window(data, sizeof data, UINT64_MAX, 1, 0, &out));
    assert(!vive_window(data, sizeof data, 1, UINT64_MAX, 0, &out));
    assert(!vive_window((uint8_t *)&out, sizeof out, 0, 1, 0, &out));
    assert(!vive_separate(data, 4, data + 3, 2));
    assert(calls == before);

    data[5] = 0x2b;
    assert(vive_split(data, sizeof data, 5) && data[4] == 0x2b);
    assert(vive_separate(data, 4, data + 4, 2) && data[3] == 0x2b);
    before = calls;
    assert(!vive_split(data, sizeof data, sizeof data));
    assert(calls == before);

    memset(data, 0xff, sizeof data);
    assert(vive_joined(data, 6, data + 6, 6));
    for (size_t i = 0; i < sizeof data; ++i) assert(data[i] == 0);
}
