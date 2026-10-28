#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void *backing;
static unsigned attempts, allocated, released;
static uint64_t final_word;
static int deny;
static void *observed_realloc(void *old, size_t bytes) {
    if (old || backing || bytes != sizeof(uint64_t)) abort();
    ++attempts;
    if (deny) return NULL;
    backing = malloc(bytes);
    if (backing) ++allocated;
    return backing;
}
static void observed_free(void *data) {
    if (!data) return;
    if (data != backing || released) abort();
    final_word = *(uint64_t *)data;
    ++released;
    backing = NULL;
    free(data);
}
#define VV_REALLOC observed_realloc
#define VV_FREE observed_free
#include "generated.c"

int main(void) {
    uint64_t mode, generation;
    while (scanf("%" SCNu64 " %" SCNu64 " %d", &mode, &generation, &deny) == 3) {
        uint64_t results[4] = {29, 29, 29, 29};
        attempts = allocated = released = 0;
        final_word = 0;
        int ok = vive_owned_read(mode, generation, results, results+1, results+2, results+3);
        printf("%" PRIu64 " %" PRIu64 " %d %d %" PRIu64 " %" PRIu64
               " %" PRIu64 " %" PRIu64 " %u %u %u %" PRIu64 "\n",
               mode, generation, deny, ok, results[0], results[1], results[2],
               results[3], attempts, allocated, released, final_word);
        if (backing) abort();
    }
    return ferror(stdin) != 0;
}
