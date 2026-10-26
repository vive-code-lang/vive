/* Isolated allocation-failure and sparse element lifetime checks. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static bool fail;
static void *outer;
static unsigned requests, releases, child_requests;
static uint64_t dropped[4];
static size_t ndropped;

static void *outer_alloc(void *old, size_t bytes) {
    assert(!old);
    ++requests;
    if (fail) return NULL;
    outer = malloc(bytes);
    assert(outer);
    return memset(outer, 0xa5, bytes);
}

static void *child_alloc(size_t bytes) {
    ++child_requests;
    return fail ? NULL : malloc(bytes);
}

static void observed_free(void *p) {
    if (!p) return;
    if (p == outer) {
        outer = NULL;
        ++releases;
    } else {
        assert(ndropped < sizeof(dropped) / sizeof(dropped[0]));
        dropped[ndropped++] = *(uint64_t *)p;
    }
    free(p);
}

#define VV_REALLOC outer_alloc
#define VV_MALLOC child_alloc
#define VV_FREE observed_free
#include "values.h"

int main(void) {
    vv_slots s = {0};
    assert(vv_slots_init(&s, 0, sizeof(vv_owner)) && !requests);
    assert(!vv_slots_has(&s, 0) && !vv_slots_vacant(&s, 0));
    vv_slots_free(&s);
    assert(!vv_slots_init(&s, UINT64_MAX, sizeof(vv_owner)));
    assert(!vv_slots_init(&s, 1, SIZE_MAX) && !requests);
    assert(vv_slots_init(&s, 8, sizeof(vv_owner)) && requests == 1);
    assert(!vv_slots_vacant(&s, s.cap) && !vv_slots_has(&s, UINT64_MAX));

    vv_owner *elements = s.data;
    vv_owner empty;
    assert(vv_owner_from(&empty, NULL, 0) && !empty.data && !empty.len && !child_requests);
    size_t indices[] = {0, 3, 7, 5};
    for (size_t j = 0; j < 4; ++j) {
        size_t i = indices[j];
        assert(vv_slots_vacant(&s, i));
        uint64_t words[] = {10 * (i + 1), UINT64_MAX, i};
        assert(vv_owner_from(&elements[i], words, 3));
        assert(elements[i].len == 3 && !memcmp(elements[i].data, words, sizeof(words)));
        vv_slots_occupy(&s, i);
    }
    assert(s.len == 4 && !vv_slots_vacant(&s, 7));
    fail = true;
    assert(!vv_slots_init(&s, 16, sizeof(vv_owner)) && requests == 2);
    assert(s.data == elements && s.len == 4 && s.cap == 8);
    assert(vv_slots_has(&s, 3));
    vv_owner popped = elements[3];
    assert(!vv_owner_from(&popped, NULL, SIZE_MAX) && child_requests == 4);
    assert(!vv_owner_from(&popped, popped.data, popped.len) && child_requests == 5);
    assert(popped.data == elements[3].data && popped.len == 3 && popped.data[2] == 3);
    vv_slots_vacate(&s, 3);
    assert(!vv_slots_has(&s, 3) && vv_slots_vacant(&s, 3) && s.len == 3);
    for (size_t i = s.cap; i-- > 0;)
        if (vv_slots_has(&s, i)) vv_owner_drop(&elements[i]);
    vv_slots_free(&s);
    assert(!s.data && !s.used && !s.len && !s.cap && releases == 1);
    assert(ndropped == 3 && dropped[0] == 80 && dropped[1] == 60 && dropped[2] == 10);
    assert(popped.data[0] == 40);
    vv_owner_drop(&popped);
    assert(ndropped == 4 && dropped[3] == 40);

    uint64_t h = vv_hash_step(vv_hash_step(vv_hash_step(VV_HASH_SEED, 0), 1), UINT64_MAX);
    assert(vv_hash_finish(VV_HASH_SEED) == UINT64_C(0xf52a15e9a9b5e89b));
    assert(vv_hash_finish(h) == UINT64_C(0x31fc6bc997ebbcce));
}
