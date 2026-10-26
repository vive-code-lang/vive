#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

/* The owning fixture allocates one two-word payload per input element and one
   vector backing store. Sorting and selection must make no further requests. */
enum { limit = 1024 };
static void *payloads[limit], *backing;
static unsigned ids[limit], created, released;
static const uint8_t *original;

static void *new_payload(size_t bytes) {
    assert(bytes == 16 && created < limit);
    return payloads[created++] = malloc(bytes);
}
static void *new_vector(void *old, size_t bytes) {
    assert(!old && !backing);
    return backing = malloc(bytes);
}
static void release(void *p) {
    if (!p) return;
    if (p == backing) {
        backing = NULL;
    } else {
        unsigned id = 0;
        while (id < created && payloads[id] != p) ++id;
        assert(id < created);
        const uint64_t *data = p;
        assert(data[0] == original[id] && data[1] == (original[id] ^ 90u));
        payloads[id] = NULL;
        ids[released++] = id;
    }
    free(p);
}
#define VV_MALLOC new_payload
#define VV_REALLOC new_vector
#define VV_FREE release
#include "owners.c"

bool tracked_order(const uint8_t *src, size_t n, uint64_t op, uint64_t nth,
                   uint8_t *out, uint64_t *status, unsigned *order) {
    assert(n <= limit);
    original = src;
    created = released = 0;
    bool ok = vive_owner_trace(src,n,op,nth,out,n,status);
    assert(ok && created == n && released == n && !backing);
    for (size_t i = 0; i < n; ++i) order[i] = ids[n-1-i];
    return ok;
}
