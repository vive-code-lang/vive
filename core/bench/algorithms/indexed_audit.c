#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

static void *owners[6], *buffer;
static size_t created, released, attempt, deny;
static uint64_t *order;

static void *payload(size_t bytes) {
    assert(bytes == sizeof(uint64_t) && created < 6);
    if (attempt++ == deny) return NULL;
    return owners[created++] = malloc(bytes);
}

static void *backing(void *old, size_t bytes) {
    assert(!old && !buffer);
    if (attempt++ == deny) return NULL;
    return buffer = malloc(bytes);
}

static void release(void *p) {
    if (!p) return;
    if (p == buffer) buffer = NULL;
    else {
        size_t i = 0;
        while (i < created && p != owners[i]) ++i;
        assert(i < created);
        order[released++] = *(uint64_t *)p;
        owners[i] = NULL;
    }
    free(p);
}

#define VV_FREE release
#define VV_MALLOC payload
#define VV_REALLOC backing
#include "unit.c"

bool edit_trace(uint64_t op, uint64_t i, uint64_t j, uint64_t k, size_t denied,
                uint64_t *result, uint64_t *free_order) {
    attempt = created = released = 0;
    deny = denied;
    order = free_order;
    bool ok = vive_edit(op, i, j, k, result);
    assert(!buffer && released == created);
    return ok;
}

#ifdef INDEXED_STANDALONE
int main(void) {
    uint64_t result, ids[6];
    for (unsigned op = 0; op < 4; ++op)
        for (unsigned i = 0; i <= 6; ++i)
            for (unsigned j = 0; j <= 6; ++j)
                for (unsigned k = 0; k <= 6; ++k)
                    assert(edit_trace(op, i, j, k, SIZE_MAX, &result, ids));
    for (size_t n = 0; n < 7; ++n)
        assert(!edit_trace(0, 2, 0, 0, n, &result, ids));
}
#endif
