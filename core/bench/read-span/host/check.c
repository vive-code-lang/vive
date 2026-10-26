#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

bool vive_read_at(const uint64_t *, size_t, uint64_t, uint64_t *);
bool vive_count_words(const uint64_t *, size_t, uint64_t *);
bool vive_retry_cap(const uint64_t *, size_t, uint64_t, uint64_t *);
bool vive_mixed(const uint64_t *, size_t, const uint64_t *, size_t, const uint8_t *, size_t,
                uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);

bool vive_lower_bound(const uint64_t *, size_t, uint64_t, uint64_t *);
bool vive_upper_bound(const uint64_t *, size_t, uint64_t, uint64_t *);
bool vive_binary_search(const uint64_t *, size_t, uint64_t, uint64_t *);

static void check_search(void) {
    uint64_t storage[66];
    uint64_t *data = storage + 1;
    for (size_t i = 0; i < 64; ++i) data[i] = UINT64_MAX - 64 + i / 3;
    for (size_t n = 0; n <= 64; ++n) {
        for (size_t j = 0; j <= 66; ++j) {
            uint64_t key = UINT64_MAX - 65 + j;  /* Include zero after wrapping. */
            size_t lower = 0, upper = 0;
            while (lower < n && data[lower] < key) ++lower;
            while (upper < n && data[upper] <= key) ++upper;
            uint64_t out = UINT64_MAX;
            assert(vive_lower_bound(data, n, key, &out) && out == lower);
            assert(vive_upper_bound(data, n, key, &out) && out == upper);
            out = UINT64_MAX;
            bool hit = lower != upper;
            assert(vive_binary_search(data, n, key, &out) == hit);
            assert(out == (hit ? lower : UINT64_MAX));
        }
    }
}

static bool watching;
static size_t allocations, frees;
void *__real_malloc(size_t);
void *__real_calloc(size_t, size_t);
void *__real_realloc(void *, size_t);
void __real_free(void *);
void *__wrap_malloc(size_t n) {
    allocations += watching;
    return __real_malloc(n);
}
void *__wrap_calloc(size_t n, size_t s) {
    allocations += watching;
    return __real_calloc(n, s);
}
void *__wrap_realloc(void *p, size_t n) {
    allocations += watching;
    return __real_realloc(p, n);
}
void __wrap_free(void *p) {
    frees += watching;
    __real_free(p);
}

int main(void) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *memory = mmap(NULL, 3 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(memory != MAP_FAILED);
    assert(mprotect(memory + page, page, PROT_READ | PROT_WRITE) == 0);
    uint64_t *first = (uint64_t *)(memory + page);
    uint64_t *last = (uint64_t *)(memory + 2 * page) - 3;
    first[0] = UINT64_MAX;
    last[0] = 1; last[1] = 8; last[2] = 100;
    assert(mprotect(memory + page, page, PROT_READ) == 0);

    watching = true;
    uint64_t out = 27, size = 99;
    assert(vive_read_at(first, 1, 0, &out) && out == UINT64_MAX);
    assert(vive_read_at(last, 3, 2, &out) && out == 100);
    assert(!vive_read_at(last, 3, 3, &out) && out == 100);
    assert(!vive_read_at(first, 1, UINT64_MAX, &out) && out == 100);
    assert(!vive_read_at(NULL, 0, 0, &out) && out == 100);
    assert(vive_count_words(NULL, 0, &size) && size == 0);
    assert(vive_count_words((const uint64_t *)(uintptr_t)1, 0, &size) && size == 0);
    assert(vive_count_words(last, 3, &size) && size == 3);
    assert(!vive_count_words(NULL, 1, &size));
    assert(!vive_count_words((const uint64_t *)((const char *)last + 1), 1, &size));
    assert(!vive_count_words(last, SIZE_MAX / sizeof *last + 1, &size));
    assert(!vive_count_words((const uint64_t *)(UINTPTR_MAX - 7), 2, &size));
    assert(!vive_count_words(last, 3, last + 2));
    assert(!vive_count_words(last, 3, NULL));
    assert(size == 3);

    uint64_t schedule[] = {999, 20, 4, 19, 777};
    assert(vive_retry_cap(schedule + 1, 3, 0, &out) && out == 20);
    assert(vive_retry_cap(schedule + 1, 3, 1, &out) && out == 4);
    assert(vive_retry_cap(schedule + 1, 3, UINT32_MAX, &out) && out == 19);
    assert(vive_retry_cap(last, 3, UINT64_MAX, &out) && out == 100);
    assert(!vive_retry_cap(last, 0, 0, &out) && out == 100);

    uint8_t byte = 37, written = 0;
    assert(vive_mixed(last + 1, 2, last + 1, 1, &byte, 1, &written, 1, 0, &out, &size));
    assert(written == byte && out == 16 && size == 2);
    for (uint64_t mode = 1; mode <= 2; ++mode) {
        written = 0; out = 29; size = 31;
        assert(!vive_mixed(last, 3, last, 1, &byte, 1, &written, 1, mode, &out, &size));
        assert(written == byte && out == 29 && size == 31);
    }
    written = 0;
    assert(!vive_mixed(last, 3, first, 1, &byte, 1, &written, 1, 0, &out, &out));
    assert(!vive_mixed(last, 3, first, 1, &byte, 1, &written, 1, 0, &out, last + 2));
    assert(!vive_mixed(first, 1, last, 3, &byte, 1, &written, 1, 0, last + 2, &out));
    assert(!vive_mixed(first, 1, last, 3, &byte, 1, (uint8_t *)(last + 3) - 1, 1, 0, &out, &size));
    assert(!vive_mixed(last, 3, first, 1, &byte, 1, (uint8_t *)(last + 3) - 1, 1, 0, &out, &size));
    assert(written == 0 && out == 29 && size == 31);
    uint64_t adjacent[] = {12,13,14};
    assert(vive_read_at(adjacent, 2, 1, adjacent + 2) && adjacent[2] == 13);
    assert(vive_mixed(adjacent, 1, adjacent + 1, 1, (const uint8_t *)adjacent, 1,
                      (uint8_t *)(adjacent + 2), 1, 0, &out, &size));
    assert(out == 25 && size == 1 && *(uint8_t *)(adjacent + 2) == *(uint8_t *)adjacent);
    check_search();
    watching = false;
    assert(!allocations && !frees);
    assert(munmap(memory, 3 * page) == 0);
    puts("Guard pages, alias admission, failure publication and 13,065 search calls passed with zero allocations.");
}
