#include <assert.h>
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Used only by the untimed audit. Every native allocation has the same
   aligned prefix, so freeing a queue backing cannot be mistaken for a value. */
typedef union {
    max_align_t alignment;
    struct { size_t bytes; int owner; } info;
} fifo_header;
static size_t released, front_cap, back_cap, live_count, refills, relocated;
static fifo_header *header(void *p) { return (fifo_header *)p - 1; }
static void *allocate(size_t bytes, int owner, int zero) {
    fifo_header *h = zero ? calloc(1, sizeof *h + bytes) : malloc(sizeof *h + bytes);
    if (!h) return NULL;
    h->info.bytes = bytes;
    h->info.owner = owner;
    return h+1;
}
static void *resize(void *p, size_t bytes) {
    fifo_header *h = realloc(p ? header(p) : NULL, sizeof *h + bytes);
    if (!h) return NULL;
    h->info.bytes = bytes;
    h->info.owner = 0;
    return h+1;
}
static void release(void *p) {
    if (!p) return;
    fifo_header *h=header(p);
    if (h->info.owner) {
        uint64_t *words=p;
        assert(h->info.bytes == 16 && words[0] == released && words[1] == (released ^ 90));
        ++released;
    }
    free(h);
}
#define VV_MALLOC(n) allocate((n),1,0)
#define VV_CALLOC(n,s) allocate((n)*(s),0,1)
#define VV_REALLOC(p,n) resize((p),(n))
#define VV_FREE(p) release(p)
