#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>

/* Test allocator. Every successful resize relocates. Trace client owners by their
   original allocation attempt, even when a duplicate has equal contents. */
#ifndef VIVE_OWNER_TRACE_CAPACITY
#define VIVE_OWNER_TRACE_CAPACITY 64
#endif
enum { trace_capacity = VIVE_OWNER_TRACE_CAPACITY };
static struct block { void *ptr; size_t bytes; unsigned attempt; bool client; } live[trace_capacity];
static unsigned count, attempts, deny;
static struct event { unsigned attempt; size_t bytes; uint64_t head; } events[trace_capacity];
static unsigned n_events;

static void *fresh(size_t bytes, bool client, bool zero) {
    unsigned attempt = attempts++;
    if (attempt == deny) return NULL;
    void *p = malloc(bytes);
    assert(p && count < trace_capacity);
    memset(p, zero ? 0 : 0xa5, bytes);
    live[count++] = (struct block){p, bytes, attempt, client};
    return p;
}
static unsigned index_of(void *p) {
    unsigned i = 0;
    while (i < count && live[i].ptr != p) ++i;
    assert(i < count);
    return i;
}
static void release(void *p) {
    if (!p) return;
    unsigned i = index_of(p);
    struct block b = live[i];
    if (b.client) {
        const uint64_t *words = p;
        assert(n_events < trace_capacity && (b.bytes == 8 || b.bytes == 16));
        if (b.bytes == 16) assert(words[1] == (words[0] ^ 90));
        events[n_events++] = (struct event){b.attempt, b.bytes, words[0]};
    }
    live[i] = live[--count];
    free(p);
}
static void *move(void *old, size_t bytes) {
    void *p = fresh(bytes, false, false);
    if (old && p) {
        struct block b = live[index_of(old)];
        assert(!b.client);
        memcpy(p, old, b.bytes < bytes ? b.bytes : bytes);
        release(old);
    }
    return p;
}
#define VV_MALLOC(n) fresh((n), true, false)
#define VV_CALLOC(n, s) fresh((n) * (s), false, true)
#define VV_REALLOC move
#define VV_FREE release

static void trace_begin(int denied) {
    attempts = n_events = 0;
    deny = (unsigned)denied;
}

static void trace_print(bool ok, uint64_t digest) {
    assert(count == 0);
    printf("%u %" PRIu64 " %u", ok, digest, attempts);
    for (unsigned i = 0; i < n_events; ++i)
        printf(" %u,%zu,%" PRIu64, events[i].attempt, events[i].bytes, events[i].head);
    putchar('\n');
}
