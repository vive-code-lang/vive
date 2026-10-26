/* Interpose the actual libc symbols used by the generated production object. */
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>

#ifdef __APPLE__
#include <malloc/malloc.h>
static void *real_malloc(size_t n) { return malloc_zone_malloc(malloc_default_zone(), n); }
static void *real_calloc(size_t n, size_t s) { return malloc_zone_calloc(malloc_default_zone(), n, s); }
static void *real_realloc(void *p, size_t n) {
    return malloc_zone_realloc(p ? malloc_zone_from_ptr(p) : malloc_default_zone(), p, n);
}
static void real_free(void *p) { if (p) malloc_zone_free(malloc_zone_from_ptr(p), p); }
#else /* Linux/glibc, like the allocation benchmark. */
extern void *__libc_malloc(size_t), *__libc_calloc(size_t, size_t), *__libc_realloc(void *, size_t);
extern void __libc_free(void *);
#define real_malloc __libc_malloc
#define real_calloc __libc_calloc
#define real_realloc __libc_realloc
#define real_free __libc_free
#endif

static bool active, key_dropped;
static int deny, attempts, releases;
static char calls[7];
static void *key;

static bool refused(char kind) {
    if (!active) return false;
    if (attempts >= 6) _Exit(64); /* No stdio or allocator recursion inside malloc. */
    calls[attempts++] = kind;
    return attempts == deny;
}

void *malloc(size_t n) {
    if (refused('m')) return NULL;
    void *p = real_malloc(n);
    if (active && attempts == 6 && n == 2 * sizeof(uint64_t)) key = p;
    return p;
}
void *calloc(size_t n, size_t size) { return refused('c') ? NULL : real_calloc(n, size); }
void *realloc(void *p, size_t n) { return refused(p ? 'r' : 'n') ? NULL : real_realloc(p, n); }
void free(void *p) {
    if (active && p) {
        ++releases;
        if (p == key) key_dropped = true;
    }
    real_free(p);
}

extern bool vive_allocation_edges(uint64_t x, uint64_t *result);

int main(int argc, char **argv) {
    assert(argc == 3);
    deny = atoi(argv[1]);
    uint64_t input = strtoull(argv[2], NULL, 10);
    uint64_t result = 0;
    active = true;
    bool ok = vive_allocation_edges(input, &result);
    active = false;
    printf("%d %" PRIu64 " %s %d %d\n", ok, result, calls, releases, key_dropped);
}
