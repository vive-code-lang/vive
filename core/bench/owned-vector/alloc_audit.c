// Untimed Linux/glibc check. The production binaries do not link this file.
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
    void *p = __libc_realloc(old, size);
    if (active) {
        if (!old) account(p, size, &by_realloc_null);
        else if (!size && !p) ++releases;
        else if (p) ++resizes;
    }
    return p;
}
void free(void *p) {
    if (active && p) ++releases;
    __libc_free(p);
}
void allocation_audit_begin(void) { active = true; }
void allocation_audit_end(void) {
    active = false;
    fprintf(stderr, "%zu %zu %zu %zu %zu %zu\n", by_malloc, by_calloc, by_realloc_null,
            releases, resizes, payload_sizes);
}
