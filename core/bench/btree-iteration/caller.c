#include "trace.h"
#include <inttypes.h>
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef TREE_INSTRUCTIONS
#include <valgrind/callgrind.h>
#endif

static size_t live, attempts;
static int denied;
static bool refuse(void) { return attempts++ == (size_t)denied; }
void *tree_malloc(size_t n) {
    if (refuse()) return NULL;
    void *p = malloc(n);
    live += p != NULL;
    return p;
}
void *tree_calloc(size_t n, size_t size) {
    if (refuse()) return NULL;
    void *p = calloc(n, size);
    live += p != NULL;
    return p;
}
void *tree_realloc(void *old, size_t size) {
    if (refuse()) return NULL;
    bool fresh = old == NULL;
    void *p = realloc(old, size);
    live += fresh && p;
    return p;
}
void tree_free(void *p) {
    if (p) { assert(live); --live; }
    free(p);
}

typedef bool trace_fn(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t,
                      uint8_t *, size_t, uint64_t *);
#ifdef TREE_STOCK
#ifndef TREE_RUST_OFFSET
#define TREE_RUST_OFFSET 0
#endif
extern bool rust_tree_trace(int, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint8_t *, size_t, uint64_t *);
#else
extern trace_fn vive_map_trace, vive_set_trace;
#endif

static size_t decode(const char *hex, uint8_t *bytes) {
    size_t n = hex[0] == '-' ? 0 : strlen(hex)/2;
    for (size_t i = 0; i < n; ++i) {
        char pair[3] = {hex[2*i], hex[2*i+1], 0};
        bytes[i] = (uint8_t)strtoul(pair, NULL, 16);
    }
    return n;
}

int main(void) {
    int mode;
    uint64_t fork;
    char keys_hex[513], plan_hex[1025];
    uint8_t keys[256], plan[512], output[8*(512+1)+2];
    while (scanf("%d %" SCNu64 " %d %512s %1024s", &mode,&fork,&denied,keys_hex,plan_hex) == 5) {
        size_t size = decode(keys_hex,keys), n = decode(plan_hex,plan);
        size_t capacity = 8*(n+1);
        memset(output,0xa5,capacity+2);
        uint64_t written = UINT64_MAX;
        attempts = 0;
#ifdef TREE_INSTRUCTIONS
        CALLGRIND_START_INSTRUMENTATION;
        CALLGRIND_ZERO_STATS;
#endif
#ifdef TREE_STOCK
        bool ok = rust_tree_trace(mode + TREE_RUST_OFFSET,keys,size,plan,n,fork,output+1,capacity,&written);
#else
        bool ok = (mode ? vive_set_trace : vive_map_trace)(keys,size,plan,n,fork,output+1,capacity,&written);
#endif
#ifdef TREE_INSTRUCTIONS
        CALLGRIND_STOP_INSTRUMENTATION;
#endif
        assert(!live && output[0] == 0xa5 && output[capacity+1] == 0xa5);
        printf("%u %" PRIu64 " %zu ",ok,written,attempts);
        for (size_t i=0; i<capacity; ++i) printf("%02x",output[i+1]);
        putchar('\n');
    }
    return ferror(stdin);
}
