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
    if (argc != 5) return 2;
    uint64_t inputs[4];
    for (int i = 0; i < 4; ++i) {
        char *end;
        inputs[i] = strtoull(argv[i + 1], &end, 10);
        if (*end) return 2;
    }
    if (inputs[3] > 1) return 2;
    deny = inputs[3];
    uint64_t words[4] = {17, 29, 41, 53};
    bool ok = vive_staged_observe(inputs[0], inputs[1], inputs[2], words, words+1, words+2, words+3);
    if (backing) abort();
    printf("{\"ok\":%s,\"words\":[%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64
           "],\"attempts\":%u,\"allocations\":%u,\"releases\":%u,\"final_word\":%" PRIu64 "}\n",
           ok ? "true" : "false", words[0], words[1], words[2], words[3],
           attempts, allocations, releases, final_word);
    return 0;
}
