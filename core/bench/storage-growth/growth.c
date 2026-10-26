#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static struct { void *p; size_t bytes; } live[16];
static unsigned attempt, deny, count;

static unsigned slot(void *p) {
    unsigned i = 0;
    while (i < count && live[i].p != p) ++i;
    assert(i < count);
    return i;
}
static void *fresh(size_t n) {
    if (attempt++ == deny) return NULL;
    void *p = malloc(n);
    assert(p && count < 16);
    memset(p, 0xa5, n);
    live[count].p = p;
    live[count++].bytes = n;
    return p;
}
static void release(void *p) {
    if (!p) return;
    unsigned i = slot(p);
    free(p);
    live[i] = live[--count];
}
static void *relocate(void *old, size_t n) {
    void *p = fresh(n);
    if (!old || !p) return p;
    size_t bytes = live[slot(old)].bytes;
    assert(bytes <= n);
    memcpy(p, old, bytes);
    release(old);
    return p;
}

#define VV_MALLOC fresh
#define VV_REALLOC relocate
#define VV_FREE release
#include "unit.c"

int main(int argc, char **argv) {
    assert(argc == 4);
    deny = (unsigned)strtol(argv[2], NULL, 10);
    uint64_t result = 0;
    assert(vive_grow(strtoull(argv[1],NULL,10), &result));
    assert(result == strtoull(argv[3],NULL,10) && count == 0);
    deny = UINT32_MAX;
    vv_slots slots;
    assert(vv_slots_init(&slots,9,1));
    for (size_t i = 0; i < 9; i += 2) {
        ((uint8_t *)slots.data)[i] = (uint8_t)(i + 11);
        vv_slots_occupy(&slots,i);
    }
    assert(vv_slots_reserve(&slots,10,1));
    assert(slots.len == 5 && slots.cap == 10);
    for (size_t i = 0; i < 10; ++i) {
        assert(vv_slots_has(&slots,i) == (i%2 == 0));
        if (vv_slots_has(&slots,i)) assert(((uint8_t *)slots.data)[i] == i + 11);
    }
    vv_slots_free(&slots);
    assert(count == 0);
}
