/* Standalone allocator test: growth always moves the backing allocation. */
#include <assert.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

static bool fail;
static void *child, *backing;
static size_t backing_size, allocations, releases, relocations;

static void *audit_calloc(size_t count, size_t size) {
    if (fail) return NULL;
    child = calloc(count, size);
    assert(child);
    ++allocations;
    return child;
}

static void *audit_realloc(void *old, size_t size) {
    if (fail) return NULL;
    assert(old == backing && size > backing_size);
    void *next = malloc(size);
    assert(next);
    if (old) {
        memcpy(next, old, backing_size);
        free(old);
        ++relocations;
    } else {
        ++allocations;
    }
    backing = next;
    backing_size = size;
    return next;
}

static void audit_free(void *p) {
    if (!p) return;
    if (p == child) child = NULL;
    else {
        assert(p == backing);
        backing = NULL;
        backing_size = 0;
    }
    ++releases;
    free(p);
}

#define VV_CALLOC audit_calloc
#define VV_REALLOC audit_realloc
#define VV_FREE audit_free
#include "vive_core.h"

struct record { uint64_t key; vv_owner payload; };

int main(void) {
    vv_owner owner = {0};
    vv_buffer buf = {0};
    fail = true;
    assert(vv_owner_new(&owner, 0) && !owner.data && !owner.len);
    assert(vv_buffer_init(&buf, 0, sizeof(struct record)) && !buf.data && !buf.cap);
    assert(!vv_owner_new(&owner, 2) && !owner.data);
    assert(!vv_buffer_init(&buf, 1, sizeof(struct record)) && !buf.data);

    fail = false;
    assert(!vv_owner_new(&owner, UINT64_MAX));
    assert(vv_owner_new(&owner, 2) && owner.data[1] == 0);
    owner.data[1] = 351;
    uint64_t *identity = owner.data;
    assert(vv_buffer_init(&buf, 1, sizeof(struct record)));
    ((struct record *)buf.data)[buf.len++] = (struct record){12, owner};
    owner = (vv_owner){0};

    void *before = buf.data;
    fail = true;
    assert(!vv_buffer_reserve(&buf, 8, sizeof(struct record)));
    assert(vv_buffer_reserve(&buf, 0, sizeof(struct record)));
    fail = false;
    assert(!vv_buffer_reserve(&buf, UINT64_MAX, sizeof(struct record)));
    assert(buf.data == before && buf.len == 1 && buf.cap == 1);
    assert(vv_buffer_reserve(&buf, 8, sizeof(struct record)) && relocations == 1);
    struct record *popped = buf.data;
    assert(buf.cap == 8 && buf.len == 1 && popped->key == 12);
    assert(popped->payload.data == identity && popped->payload.data[1] == 351);
    owner = popped->payload;
    --buf.len;
    vv_buffer_free(&buf);
    assert(!buf.data && !buf.len && !buf.cap && owner.data[1] == 351);
    vv_owner_drop(&owner);
    assert(!owner.data && !owner.len && allocations == 2 && releases == allocations);
}
