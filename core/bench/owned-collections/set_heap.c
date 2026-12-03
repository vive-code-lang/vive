// Untimed glibc interposer for one complete set invocation (up to 65,536 keys).
#include "../owned-vector/heap_ledger.h"
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);

static size_t allocations, frees, resizes, payloads[2][4];
static bool active;

static void record(void *p, size_t bytes, bool zeroed) {
    if (!active || !p) return;
    ++allocations;
    heap_acquire(p, bytes);
    // Both words must be written by the measured code before free.
    if (bytes == 16) {
        assert(!zeroed);
        memset(p, 0xff, bytes);
    }
}

void *malloc(size_t n) {
    void *p = __libc_malloc(n);
    record(p, n, false);
    return p;
}

void *calloc(size_t n, size_t width) {
    void *p = __libc_calloc(n, width);
    record(p, n * width, true);
    return p;
}

static void record_release(void *p) {
    if (!active || !p) return;
    if (heap_release((uintptr_t)p) == 16) {
        uint64_t words[2];
        memcpy(words, p, sizeof words);
        assert(words[0] < 2 && words[1] < 4);
        ++payloads[words[0]][words[1]];
    }
    ++frees;
}

void *realloc(void *old, size_t n) {
    uintptr_t old_address = (uintptr_t)old;
    if (old && !n) record_release(old); // glibc frees old and returns NULL.
    void *p = __libc_realloc(old, n);
    if (!old_address) {
        record(p, n, false);
    } else if (active && p) {
        ++resizes;
        heap_resize(old_address, p, n);
    }
    return p;
}

void free(void *p) {
    record_release(p);
    __libc_free(p);
}

void allocation_audit_begin(void) { active = true; }
void allocation_audit_end(void) {
    active = false;
    assert(!heap_counts.live_blocks && allocations == frees);
    fprintf(stderr, "%zu %zu %zu %zu %zu", allocations, frees, resizes,
            heap_counts.peak_requested_bytes, heap_counts.total_requested_bytes);
    for (int lo = 0; lo < 2; ++lo)
        for (int hi = 0; hi < 4; ++hi) fprintf(stderr, " %zu", payloads[lo][hi]);
    fputc('\n', stderr);
}
