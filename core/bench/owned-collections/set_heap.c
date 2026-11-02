// Untimed glibc interposer for one complete set invocation (up to 65,536 keys).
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

enum { capacity = 1 << 20 };  // More than the largest trace's total allocations.
static struct allocation { void *address; size_t bytes; } table[capacity];
static size_t allocations, frees, payloads[2][4], live, peak, requested;
static bool active;

static struct allocation *entry(void *p) {
    size_t i = (((uintptr_t)p >> 4) * UINT64_C(11400714819323198485)) >> 44;
    while (table[i].address && table[i].address != p) i = (i + 1) % capacity;
    return &table[i];
}

static void record(void *p, size_t bytes, bool zeroed) {
    if (!active || !p) return;
    ++allocations;
    assert(bytes && allocations < capacity);
    struct allocation *a = entry(p);
    assert(!a->bytes);
    a->address = p;
    a->bytes = bytes;
    requested += bytes;
    live += bytes;
    if (peak < live) peak = live;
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

void *realloc(void *old, size_t n) {
    // None of the set implementations resize a live block in this trace.
    assert(!active || !old);
    void *p = __libc_realloc(old, n);
    record(p, n, false);
    return p;
}

void free(void *p) {
    if (active && p) {
        struct allocation *a = entry(p);
        assert(a->bytes);
        if (a->bytes == 16) {
            uint64_t words[2];
            memcpy(words, p, sizeof words);
            assert(words[0] < 2 && words[1] < 4);
            ++payloads[words[0]][words[1]];
        }
        live -= a->bytes;
        a->bytes = 0;
        ++frees;
    }
    __libc_free(p);
}

void allocation_audit_begin(void) { active = true; }
void allocation_audit_end(void) {
    active = false;
    assert(!live && allocations == frees);
    fprintf(stderr, "%zu %zu %zu %zu", allocations, frees, peak, requested);
    for (int lo = 0; lo < 2; ++lo)
        for (int hi = 0; hi < 4; ++hi) fprintf(stderr, " %zu", payloads[lo][hi]);
    fputc('\n', stderr);
}
