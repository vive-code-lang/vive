// Untimed Linux/glibc check. The production binaries do not link this file.
#include "alloc_audit.h"
#ifdef OWNED_AUDIT_HEAP
#include "heap_ledger.h"
#endif
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef ALLOCATION_PAYLOAD_WORDS
#define ALLOCATION_PAYLOAD_WORDS 2
#endif

extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);

static bool active;
static size_t by_malloc, by_calloc, by_realloc_null, releases, resizes, payload_sizes;

static void account(void *p, size_t size, size_t *source) {
    if (active && p) {
        ++*source;
#ifdef OWNED_AUDIT_HEAP
        heap_acquire(p, size);
#endif
        if (size == ALLOCATION_PAYLOAD_WORDS * sizeof(uint64_t)) ++payload_sizes;
    }
}
void *malloc(size_t size) {
    void *p = __libc_malloc(size);
    account(p, size, &by_malloc);
    return p;
}
void *calloc(size_t count, size_t size) {
    void *p = __libc_calloc(count, size);
    account(p, size * count, &by_calloc);
    return p;
}
void *realloc(void *old, size_t size) {
    uintptr_t old_address = (uintptr_t)old;
    void *p = __libc_realloc(old, size);
    if (active) {
        if (!old_address) account(p, size, &by_realloc_null);
        else if (!size && !p) {
            ++releases;
#ifdef OWNED_AUDIT_HEAP
            heap_release(old_address);
#endif
        } else if (p) {
            ++resizes;
#ifdef OWNED_AUDIT_HEAP
            heap_release(old_address);
            heap_acquire(p, size);
#endif
        }
    }
    return p;
}
void free(void *p) {
    if (active && p) {
        ++releases;
#ifdef OWNED_AUDIT_HEAP
        heap_release((uintptr_t)p);
#endif
    }
    __libc_free(p);
}
#ifdef OWNED_AUDIT_HEAP
struct allocation_heap allocation_audit_heap(void) { return heap_counts; }
#endif
void allocation_audit_begin(void) { active = true; }
void allocation_audit_end(void) {
    active = false;
    fprintf(stderr, "%zu %zu %zu %zu %zu %zu", by_malloc, by_calloc, by_realloc_null,
            releases, resizes, payload_sizes);
#ifdef OWNED_AUDIT_HEAP
    fprintf(stderr, " %zu %zu %zu %zu", heap_counts.total_requested_bytes,
            heap_counts.peak_requested_bytes, heap_counts.live_requested_bytes,
            heap_counts.live_usable_bytes);
#endif
    fputc('\n', stderr);
}
