/* Untimed allocator hooks for short reference/native resource traces. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

static void payload_released(const uint64_t *words, size_t bytes);
static struct { void *ptr; size_t bytes; bool payload; } allocations[512];
static size_t attempts, denial, created, released;

static void trace_begin(size_t denied) {
    attempts = created = released = 0;
    denial = denied;
}

static void *track(void *p, size_t bytes, bool payload) {
    assert(p && created < sizeof allocations / sizeof *allocations);
    allocations[created].ptr = p;
    allocations[created].bytes = bytes;
    allocations[created].payload = payload;
    ++created;
    return p;
}

static void *trace_malloc(size_t bytes) {
    if (attempts++ == denial) return NULL;
    return track(malloc(bytes), bytes, true);
}
static void *trace_calloc(size_t n, size_t bytes) {
    if (attempts++ == denial) return NULL;
    return track(calloc(n, bytes), n * bytes, false);
}
static void *trace_backing(void *old, size_t bytes) {
    assert(!old); /* These fixtures reserve their vector before filling it. */
    if (attempts++ == denial) return NULL;
    return track(malloc(bytes), bytes, false);
}
static void trace_free(void *p) {
    if (!p) return;
    size_t i = 0;
    while (i < created && allocations[i].ptr != p) ++i;
    assert(i < created);
    if (allocations[i].payload) payload_released(p, allocations[i].bytes);
    allocations[i].ptr = NULL;
    ++released;
    free(p);
}

#define VV_FREE trace_free
#define VV_MALLOC trace_malloc
#define VV_CALLOC trace_calloc
#define VV_REALLOC trace_backing
