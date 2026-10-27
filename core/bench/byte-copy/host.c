#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern bool vive_byte_copy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
extern bool vive_scalar_copy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
extern bool vive_copy_adjacent(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

typedef bool (*Copy)(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

static uint8_t *guarded(size_t page) {
    uint8_t *base = mmap(NULL, 3 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(base != MAP_FAILED && mprotect(base + page, page, PROT_READ | PROT_WRITE) == 0);
    return base + page;
}

static void expect_copy(Copy copy, uint8_t *src, uint8_t *dst, size_t page,
                        size_t a, size_t b, size_t n, size_t room) {
    memset(dst, 0xa5, page);
    uint64_t out = UINT64_MAX;
    bool ok = copy(n ? src + a : NULL, n, room ? dst + b : NULL, room, &out);
    assert(ok == (n <= room));
    assert(out == (ok ? n : UINT64_MAX));
    for (size_t i = 0; i < page; ++i)
        assert(dst[i] == (ok && i >= b && i - b < n ? src[a + i - b] : 0xa5));
}

int main(void) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *src = guarded(page), *dst = guarded(page);
    unsigned calls = 0;
    for (size_t i = 0; i < page; ++i) src[i] = (uint8_t)(i * 17 + (i >> 4));
    assert(mprotect(src, page, PROT_READ) == 0);
    Copy fns[] = {vive_byte_copy, vive_scalar_copy};
    for (unsigned arm = 0; arm < 2; ++arm) {
        Copy copy = fns[arm];
        for (size_t n = 0; n <= 129; ++n) {
            const size_t rooms[] = {0, n ? n - 1 : 0, n, n + 3};
            for (size_t r = 0; r < 4; ++r) {
                size_t room = rooms[r];
                for (unsigned edge = 0; edge < 4; ++edge) {
                    const size_t a = edge & 1 ? page - n : 3;
                    const size_t b = edge & 2 ? page - room : 5;
                    expect_copy(copy, src, dst, page, a, b, n, room);
                    ++calls;
                }
            }
        }
        const size_t large[] = {388, page / 2, page - 1, page};
        for (size_t j = 0; j < sizeof large / sizeof large[0]; ++j) {
            size_t n = large[j];
            for (size_t room = n - 1; room <= n; ++room) {
                expect_copy(copy, src, dst, page, page - n, page - room, n, room);
                ++calls;
            }
        }
        for (size_t n = 1; n <= 32; ++n) {
            memset(dst, 0x7a, page);
            uint64_t out = UINT64_MAX;
            assert(!copy(dst, n, dst + n - 1, n, &out) && out == UINT64_MAX);
            assert(!copy(src, n, dst, n, (uint64_t *)(void *)dst));
            for (size_t i = 0; i < 2*n; ++i) assert(dst[i] == 0x7a);
            calls += 2;
        }
    }
    for (size_t n = 0; n <= 129; ++n) {
        for (size_t extra = 0; extra < 3; ++extra) {
            size_t room = extra == 0 && n ? n - 1 : n + extra;
            size_t len = n + room;
            uint8_t *region = dst + page - len;
            memset(dst, 0xab, page);
            for (size_t i = 0; i < n; ++i) region[i] = (uint8_t)(i ^ 90);
            uint64_t out = UINT64_MAX;
            bool ok = vive_copy_adjacent(region, len, n, room, &out);
            assert(ok == (n <= room) && out == (ok ? n : UINT64_MAX));
            for (size_t i = 0; i < len; ++i) {
                uint8_t want = i < n ? (uint8_t)(i ^ 90) :
                    (ok && i - n < n ? (uint8_t)((i - n) ^ 90) : 0xab);
                assert(region[i] == want);
            }
            ++calls;
        }
    }
    assert(munmap(src-page, 3*page) == 0 && munmap(dst-page, 3*page) == 0);
    printf("%u guarded copy, baseline and adjacent-window calls passed\n", calls);
}
