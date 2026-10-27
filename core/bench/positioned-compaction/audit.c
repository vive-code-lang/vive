#include "../owned-vector/owner_trace.h"

static void *backing;
static unsigned storage_calls, backing_frees;
static void *storage_resize(void *old, size_t bytes) {
    assert(old == NULL && storage_calls == 0);
    ++storage_calls;
    backing = move(old, bytes);
    return backing;
}
static void observe_free(void *p) {
    if (p && p == backing) ++backing_frees;
    release(p);
}
#undef VV_REALLOC
#undef VV_FREE
#define VV_REALLOC storage_resize
#define VV_FREE observe_free
#include "unit.c"

int main(void) {
    uint64_t n, start, operation;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %d", &n, &start, &operation, &denied) == 4) {
        trace_begin(denied);
        backing = NULL;
        storage_calls = backing_frees = 0;
        uint64_t h = 0;
        bool ok = vive_probe(n, start, operation, &h);
        assert(storage_calls == 1 && backing_frees == (backing != NULL));
        trace_print(ok, h);
    }
}
