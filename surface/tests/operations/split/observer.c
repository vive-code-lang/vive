#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void *backing;
static unsigned attempts, allocations, releases;
static uint64_t final_word;
static bool deny;

static void *observed_realloc(void *old, size_t bytes) {
    if (old || backing || attempts || bytes != sizeof(uint64_t)) abort();
    ++attempts;
    if (deny) return NULL;
    backing = malloc(bytes);
    if (backing) ++allocations;
    return backing;
}

static void observed_free(void *data) {
    if (!data) return;
    if (data != backing || releases) abort();
    final_word = *(uint64_t *)data;
    ++releases;
    backing = NULL;
    free(data);
}

#define VV_REALLOC observed_realloc
#define VV_FREE observed_free
#include "generated.c"

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    char *end;
    uint64_t generation = strtoull(argv[1], &end, 10);
    if (*end) return 2;
    uint64_t stale = strtoull(argv[2], &end, 10);
    if (*end || stale > 1) return 2;
    uint64_t denied = strtoull(argv[3], &end, 10);
    if (*end || denied > 1) return 2;
    deny = denied;
    uint64_t words[5] = {17, 29, 41, 53, 65};
    bool ok = vive_split_observe(generation, stale, words, words+1, words+2, words+3, words+4);
    if (backing) abort();
    printf("{\"ok\":%s,\"words\":[%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64
           "],\"attempts\":%u,\"allocations\":%u,\"releases\":%u,\"final_word\":%" PRIu64 "}\n",
           ok ? "true" : "false", words[0], words[1], words[2], words[3], words[4],
           attempts, allocations, releases, final_word);
    return 0;
}
