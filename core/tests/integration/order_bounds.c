// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern bool vive_order(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);

static uint8_t *guarded_page(size_t page) {
    uint8_t *p = mmap(NULL, 3 * page, PROT_NONE, MAP_ANON | MAP_PRIVATE, -1, 0);
    assert(p != MAP_FAILED);
    assert(mprotect(p + page, page, PROT_READ | PROT_WRITE) == 0);
    return p + page;
}

int main(void) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *a = guarded_page(page), *b = guarded_page(page);
    for (size_t n = 0; n <= 161; ++n) {
        for (unsigned align = 0; align < 4; ++align) {
            uint8_t *x = (align & 1) ? a + page - n : a;
            uint8_t *y = (align & 2) ? b + page - n : b;
            memset(x, 0x80, n);
            memset(y, 0x80, n);
            uint64_t order;
            assert(vive_order(x, n, y, n, &order) && order == 1);
            for (size_t i = 0; i < n; ++i) {
                y[i] = 0x7f;
                assert(vive_order(x, n, y, n, &order) && order == 2);
                y[i] = 0x80;
            }
        }
    }
}
