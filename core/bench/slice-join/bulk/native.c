#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

bool vive_append_case(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t *);

int main(void) {
    uint64_t n, cap, m, first, count;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64, &n, &cap, &m, &first, &count) == 5) {
        uint64_t input[34], original[34], out[50], result = UINT64_MAX;
        assert(n <= 16 && m <= 16 && cap <= 32);
        memset(input, 0xff, sizeof(input));
        for (size_t i = 0; i < n + m; ++i) assert(scanf("%"SCNu64, &input[i + 1]) == 1);
        memcpy(original, input, sizeof(input));
        memset(out, 0xff, sizeof(out));
        assert(vive_append_case((uint8_t *)(input + 1), (n + m) * 8, (uint8_t *)(out + 1),
                                (cap + m) * 8, n, cap, m, first, count, &result));
        assert(memcmp(input, original, sizeof(input)) == 0 && out[0] == UINT64_MAX);
        size_t length = result >> 2;
        assert(length <= cap);
        printf("%"PRIu64, result);
        for (size_t i = 0; i < length; ++i) printf(" %"PRIu64, out[i + 1]);
        for (size_t i = length; i < cap; ++i) assert(out[i + 1] == UINT64_MAX);
        for (size_t i = 0; i < m; ++i) printf(" %"PRIu64, out[cap + i + 1]);
        for (size_t i = cap + m + 1; i < sizeof(out) / sizeof(*out); ++i) assert(out[i] == UINT64_MAX);
        putchar('\n');
    }
}
