#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>

/* Every successful resize relocates. Trace only client owners by their
   original allocation attempt, even when a duplicate has equal contents. */
static struct block { void *ptr; size_t bytes; unsigned attempt; bool client; } live[32];
static unsigned count, attempts, deny;
static struct event { unsigned attempt; size_t bytes; uint64_t head; } events[24];
static unsigned n_events;

static void *fresh(size_t bytes, bool client, bool zero) {
    unsigned attempt = attempts++;
    if (attempt == deny) return NULL;
    void *p = malloc(bytes);
    assert(p && count < 32);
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
        assert(n_events < 24 && (b.bytes == 8 || b.bytes == 16));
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
        assert(!b.client && b.bytes <= bytes);
        memcpy(p, old, b.bytes);
        release(old);
    }
    return p;
}
#define VV_MALLOC(n) fresh((n), true, false)
#define VV_CALLOC(n, s) fresh((n) * (s), false, true)
#define VV_REALLOC move
#define VV_FREE release
#include "unit.c"

int main(void) {
    int denied;
    unsigned mode;
    while (scanf("%u%d", &mode, &denied) == 2) {
        attempts = n_events = 0;
        deny = (unsigned)denied;
        uint64_t digest = 0;
        bool ok = vive_custody(mode, &digest);
        assert(count == 0);
        printf("%u %" PRIu64 " %u", ok, digest, attempts);
        for (unsigned i = 0; i < n_events; ++i)
            printf(" %u,%zu,%" PRIu64, events[i].attempt, events[i].bytes, events[i].head);
        putchar('\n');
    }
}
