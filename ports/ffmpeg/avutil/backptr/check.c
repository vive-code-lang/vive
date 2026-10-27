#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void av_memcpy_backptr(uint8_t *, int, int);
extern bool vive_av_backptr(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_swap_adjacent(uint8_t *, size_t, uint64_t, uint64_t *);
extern bool vive_swap_after(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

int main(void) {
    unsigned calls = 0, swaps = 0, gaps = 0, denied = 0;
    const uint64_t sentinel = UINT64_C(0x95b7ce43112d08fa);
    for (unsigned back = 0; back <= 65; ++back) {
        for (unsigned count = 0; count <= 129; ++count) {
            for (unsigned padding = 0; padding <= 2; ++padding) {
                size_t size = back + count + padding;
                uint8_t *stock = malloc(size ? size : 1);
                uint8_t *vive = malloc(size ? size : 1);
                for (size_t i = 0; i < size; ++i) stock[i] = (uint8_t)(37*i + i/5 + back);
                memcpy(vive, stock, size);
                uint64_t written = sentinel;
                if (size && count && back) {
                    assert(!vive_av_backptr(vive, back + count - 1, back, count, &written));
                    assert(written == sentinel && !memcmp(stock, vive, size));
                    ++denied;
                }
                av_memcpy_backptr(stock + back, (int)back, (int)count);
                assert(vive_av_backptr(vive, size, back, count, &written));
                assert(written == (back ? count : 0) && !memcmp(stock, vive, size));
                ++calls;
                free(vive);
                free(stock);
            }
        }
    }
    for (size_t n = 0; n <= 24; ++n) {
        for (size_t width = 0; width <= n + 1; ++width) {
            for (size_t right = 0; right <= n + 1; ++right) {
                uint8_t data[25], expect[25];
                for (size_t i = 0; i < sizeof data; ++i) data[i] = expect[i] = (uint8_t)i;
                bool fits = width <= right && right <= n && width <= n-right;
                if (fits) for (size_t i = 0; i < width; ++i) {
                    expect[i] = (uint8_t)(i + right);
                    expect[i+right] = (uint8_t)i;
                }
                uint64_t changed = sentinel;
                assert(vive_swap_after(data, n, width, right, &changed) == fits);
                assert(changed == (fits ? width : sentinel) && !memcmp(expect, data, sizeof data));
                ++gaps;
            }
        }
    }
    for (size_t n = 0; n <= 48; ++n) {
        for (size_t width = 0; width <= n + 1; ++width) {
            uint8_t data[49], expect[49];
            for (size_t i = 0; i < sizeof data; ++i) data[i] = expect[i] = (uint8_t)i;
            bool fits = width <= n/2;
            if (fits) for (size_t i = 0; i < width; ++i) {
                expect[i] = (uint8_t)(i + width);
                expect[i+width] = (uint8_t)i;
            }
            uint64_t changed = sentinel;
            assert(vive_swap_adjacent(data, n, width, &changed) == fits);
            assert(changed == (fits ? width : sentinel) && !memcmp(expect, data, sizeof data));
            ++swaps;
        }
    }
    uint8_t data[] = {11, 22};
    uint64_t out = sentinel;
    assert(!vive_av_backptr(data, sizeof data, UINT64_MAX, 2, &out));
    assert(!vive_av_backptr(data, sizeof data, 1, UINT64_MAX, &out));
    assert(!vive_swap_adjacent(data, sizeof data, UINT64_MAX, &out));
    assert(out == sentinel && data[0] == 11 && data[1] == 22);
    printf("%u stock backpointer calls, %u truncated buffers, %u adjacent and %u gapped swaps, 3 UINT64_MAX refusals\n",
           calls, denied, swaps, gaps);
}
