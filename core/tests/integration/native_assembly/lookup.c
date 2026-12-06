#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern bool vive_lookup(const uint8_t *, size_t, const uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t);

int main(void) {
    uint8_t src[420], table[2048], actual[3200], expected[3200];
    for (size_t i = 0; i < sizeof src; i++) src[i] = 71 * i;
    for (size_t i = 0; i < sizeof table; i++) table[i] = 19 * i + (i >> 8);
    for (size_t gap = 0; gap <= 7; gap += 7)
        for (size_t n = 1; n <= 131; n++)
            for (size_t width = 1; width <= 8; width *= 2)
                for (size_t entries = 255; entries <= 256; entries++) {
                    size_t pitch = n + gap;
                    memset(actual, 0xab, sizeof actual);
                    memset(expected, 0xab, sizeof expected);
                    size_t i = 0;
                    while (i < 3 * n) {
                        size_t key = src[i / n * pitch + i % n];
                        if (key >= entries) break;
                        memcpy(expected + i * width, table + key * width, width);
                        i++;
                    }
                    bool ok = vive_lookup(src, gap ? 2 * pitch + n : sizeof src, table, entries * width,
                                          width, 3, n, pitch, actual, 3 * n * width);
                    assert(ok == (i == 3 * n) && !memcmp(actual, expected, sizeof actual));
                }
}
