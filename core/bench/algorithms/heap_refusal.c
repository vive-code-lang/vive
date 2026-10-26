#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

static unsigned int backings, denied, payloads, released;
static void *owned[2];

static void *backing(void *old, size_t size) {
    assert(!old);
    if (++backings == denied) return NULL;
    return realloc(NULL, size);
}
static void *payload(size_t size) {
    assert(size == sizeof(uint64_t) && payloads < 2);
    return owned[payloads++] = malloc(size);
}
static void release(void *ptr) {
    for (unsigned int i = 0; i < payloads; ++i)
        if (ptr == owned[i]) {
            assert(i == released);
            ++released;
            owned[i] = NULL;
        }
    free(ptr);
}

#define VV_REALLOC backing
#define VV_MALLOC payload
#define VV_FREE release
#include "retry.c"

int main(int argc, char **argv) {
    assert(argc == 2);
    denied = (unsigned int)strtoul(argv[1], NULL, 10);
    uint64_t result = UINT64_MAX;
    assert(vive_retry(&result) && result == (denied != 0));
    assert(backings == 2u + (denied != 0) && payloads == 2 && released == 2);
}
