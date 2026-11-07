#include "owner_trace.h"

static size_t requested[4];
static void *backing;

static void *resize_text(void *old, size_t bytes) {
    assert(old == backing && attempts < 4);
    requested[attempts] = bytes;
    void *result = move(old, bytes);
    if (result) backing = result;
    return result;
}

static void release_text(void *ptr) {
    if (ptr) {
        assert(ptr == backing);
        backing = NULL;
    }
    release(ptr);
}

#undef VV_REALLOC
#undef VV_FREE
#define VV_REALLOC resize_text
#define VV_FREE release_text
#include "unit.c"

void storage_trace_begin(int failure) {
    assert(count == 0 && backing == NULL);
    trace_begin(failure);
}

size_t storage_trace_end(size_t *sizes) {
    assert(count == 0 && backing == NULL);
    memcpy(sizes, requested, attempts * sizeof(*sizes));
    return attempts;
}
