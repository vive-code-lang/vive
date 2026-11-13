// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern void av_memcpy_backptr(uint8_t *, int, int);
extern bool vive_backpointer(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

static bool check_case(unsigned back, unsigned count, unsigned padding) {
    const size_t length = back + count + padding;
    uint8_t expected[2 + 65 + 129 + 2 + 3];
    uint8_t actual[sizeof expected];
    expected[0] = 0xa5;
    expected[1] = 0x69;
    for (size_t i = 0; i < length; ++i)
        expected[2 + i] = (uint8_t)(37 * i + i / 5 + back);
    memset(expected + 2 + length, 0xda, sizeof expected - 2 - length);
    memcpy(actual, expected, sizeof actual);
    uint64_t written = UINT64_MAX;
    if (back && count) {
        if (vive_backpointer(actual + 2, back + count - 1, back, count, &written) ||
            written != UINT64_MAX || memcmp(actual, expected, sizeof actual))
            return false;
    }
    av_memcpy_backptr(expected + 2 + back, (int)back, (int)count);
    return vive_backpointer(actual + 2, length, back, count, &written) &&
           written == (back ? count : 0) && !memcmp(actual, expected, sizeof actual);
}

int main(void) {
    unsigned accepted = 0, truncated = 0;
    for (unsigned back = 0; back <= 65; ++back)
        for (unsigned count = 0; count <= 129; ++count)
            for (unsigned padding = 0; padding <= 2; ++padding) {
                if (!check_case(back, count, padding)) {
                    fprintf(stderr, "mismatch at back=%u count=%u padding=%u\n", back, count, padding);
                    return 1;
                }
                ++accepted;
                truncated += back && count;
            }

    const uint64_t extremes[][2] = {{UINT64_MAX, 2}, {1, UINT64_MAX}};
    const uint8_t original[] = {0xae, 11, 22, 0xbf};
    for (unsigned i = 0; i < 2; ++i) {
        uint8_t actual[sizeof original];
        uint64_t retained = UINT64_C(0x95b7ce43112d08fa);
        memcpy(actual, original, sizeof actual);
        if (vive_backpointer(actual + 1, 2, extremes[i][0], extremes[i][1], &retained) ||
            retained != UINT64_C(0x95b7ce43112d08fa) || memcmp(actual, original, sizeof actual))
            return 1;
    }
    printf("{\"stock_calls\":%u,\"short_refusals\":%u,\"extreme_refusals\":2}\n",
           accepted, truncated);
    return 0;
}
