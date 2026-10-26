/* Compile this beside the generated query. Every successful allocation must
   be the caller's one backing allocation, including when its callee faults. */
#include <assert.h>
#include <stdbool.h>
#include <stdlib.h>

static void *backing;
static unsigned attempts, releases;
static bool deny;

static void *allocate(size_t n) {
    ++attempts;
    assert(!backing);
    return backing = deny ? NULL : malloc(n);
}

static void release(void *p) {
    if (!p) return;
    assert(p == backing);
    ++releases;
    backing = NULL;
    free(p);
}

#define VV_MALLOC allocate
#define VV_FREE release
#include "query.c"

bool observed_query(uint64_t prefix, uint64_t selector, uint64_t start,
                    uint64_t count, uint64_t mode, bool refuse, uint64_t *out) {
    deny = refuse;
    attempts = releases = 0;
    bool ok = vive_query(prefix, selector, start, count, mode, out);
    assert(attempts == 1 && releases == (unsigned)!deny && !backing);
    return ok;
}
