/* Untimed native allocation/capacity probes only. Not linked into timers. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
extern void perf_alloc(uint64_t), perf_free(uint64_t), perf_resize(uint64_t, uint64_t);
extern void perf_state(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t), perf_drop(uint64_t);
typedef union {
    max_align_t alignment;
    struct { size_t bytes; int owner; } info;
} perf_header;
static perf_header *perf_header_of(void *p) { return (perf_header *)p - 1; }
static void *perf_fresh(size_t bytes, int owner, int zero) {
    perf_header *h = zero ? calloc(1, sizeof *h + bytes) : malloc(sizeof *h + bytes);
    if (!h) return NULL;
    h->info.bytes = bytes; h->info.owner = owner;
    if (!(owner && bytes == 48)) perf_alloc(bytes);
    return h + 1;
}
static void *perf_realloc(void *p, size_t bytes) {
    if (!p) return perf_fresh(bytes, 0, 0);
    perf_header *old = perf_header_of(p);
    size_t before = old->info.bytes;
    assert(!old->info.owner);
    perf_header *h = realloc(old, sizeof *h + bytes);
    if (!h) return NULL;
    h->info.bytes = bytes;
    perf_resize(before, bytes);
    return h + 1;
}
static void perf_release(void *p) {
    if (!p) return;
    perf_header *h = perf_header_of(p);
    if (h->info.owner && h->info.bytes == 48) {
        const uint64_t *w = p;
        assert(w[0] == UINT64_C(1296389185));
        perf_state(w[1], w[2], w[3], w[4], w[5]);
    } else {
        if (h->info.owner) {
            const uint64_t *w = p;
            assert(h->info.bytes == 16 && w[1] == (w[0] ^ 90));
            perf_drop(w[0]);
        }
        perf_free(h->info.bytes);
    }
    free(h);
}
#define VV_MALLOC(n) perf_fresh((n), 1, 0)
#define VV_CALLOC(n,s) perf_fresh((n)*(s), 0, 1)
#define VV_REALLOC(p,n) perf_realloc((p), (n))
#define VV_FREE(p) perf_release(p)
