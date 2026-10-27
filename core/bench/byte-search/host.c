/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

bool vive_byte_find(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

static void compare(const uint8_t *data, size_t size, uint64_t start, uint64_t value)
{
    const uint8_t *found = NULL;
    if (start < size && value <= UINT8_MAX)
        found = memchr(data + start, value, size - start);
    uint64_t at = UINT64_MAX;
    assert(vive_byte_find(data, size, start, value, &at));
    assert(at == (found ? (size_t)(found - data) : size));
}

int main(void)
{
    size_t page = sysconf(_SC_PAGESIZE);
    uint8_t *base = mmap(NULL, 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(base != MAP_FAILED && mprotect(base, page, PROT_READ | PROT_WRITE) == 0);
    unsigned cases = 0;
    for (size_t n = 0; n <= 48; ++n) {
        uint8_t *data = base + page - n;
        for (unsigned pattern = 0; pattern < 3; ++pattern) {
            for (size_t i = 0; i < n; ++i)
                data[i] = pattern == 0 ? (17*i + n) : pattern == 1 ? (i % 3 != 0) : 254 + (i % 7 == 0);
            for (unsigned v = 0; v <= 256; ++v) {
                for (size_t start = 0; start <= n + 1; ++start) {
                    compare(data, n, start, v);
                    ++cases;
                }
                compare(data, n, UINT64_MAX, v);
                ++cases;
            }
        }
    }
    assert(munmap(base, 2 * page) == 0);
    printf("%u positions match memchr at the protected boundary\n", cases);
    return 0;
}
