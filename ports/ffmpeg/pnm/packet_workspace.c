/* Compile stream.c alone with its allocation calls redirected here. */
#include "stream.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static struct { uintptr_t addr; size_t size; } slots[4];
static size_t live, peak, largest, events;

static void observe(uintptr_t old, void *p, size_t size) {
    for (size_t i = 0; i < sizeof(slots)/sizeof(*slots); ++i) {
        if (slots[i].addr != old) continue;
        live -= slots[i].size;
        slots[i].addr = (uintptr_t)p;
        slots[i].size = size;
        live += size;
        if (live > peak) peak = live;
        if (size > largest) largest = size;
        ++events;
        return;
    }
    assert(0 && "unaccounted stream allocation");
}

void *pnm_measured_malloc(size_t n) {
    void *p = malloc(n);
    if (p) observe(0, p, n);
    return p;
}
void *pnm_measured_realloc(void *p, size_t n) {
    uintptr_t old = (uintptr_t)p;
    void *next = realloc(p,n);
    if (next) observe(old, next, n);
    return next;
}
void pnm_measured_free(void *p) {
    if (p) observe((uintptr_t)p, NULL, 0);
    free(p);
}

int main(void) {
    int status = pnm_stream_decode(stdin, "-", false, "pgm", "gray", UINT64_MAX, false,
                                   (struct ViveImageTarget){ .filter=VIVE_SWS_BICUBIC });
    assert(!live);
    fprintf(stderr,"workspace %zu %zu %zu %zu\n",peak,largest,events,live);
    return status;
}
