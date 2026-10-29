#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void *backing;
static uint64_t released_word;
static unsigned attempts, releases;
static int deny;

static void *allocate_backing(void *old, size_t bytes) {
    assert(!old && !backing && bytes == sizeof(uint64_t));
    ++attempts;
    if (deny) return NULL;
    return backing = malloc(bytes);
}

static void release_backing(void *ptr) {
    if (!ptr) return;
    assert(ptr == backing && releases == 0);
    released_word = *(const uint64_t *)ptr;
    ++releases;
    backing = NULL;
    free(ptr);
}

#define VV_REALLOC allocate_backing
#define VV_FREE release_backing
#include "generated.c"

int main(void) {
    uint64_t gen, target, ack;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %d", &gen, &target, &ack, &deny) == 4) {
        uint64_t kind = 29, data = 29, identity = 29, receipt = 29;
        attempts = releases = 0;
        released_word = 0;
        int ok = vive_finish_probe(gen, target, ack, &kind, &data, &identity, &receipt);
        assert(!backing);
        printf("%d %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %u %u %" PRIu64 "\n",
               ok, kind, data, identity, receipt, attempts, releases, released_word);
    }
    return ferror(stdin) != 0;
}
