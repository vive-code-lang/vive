#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static size_t attempts, deny, live;

static void *take_malloc(size_t size) {
    if (++attempts == deny) return NULL;
    void *p = malloc(size);
    live += p != NULL;
    return p;
}

static void *take_calloc(size_t count, size_t size) {
    if (++attempts == deny) return NULL;
    void *p = calloc(count, size);
    live += p != NULL;
    return p;
}

static void *take_realloc(void *old, size_t size) {
    if (++attempts == deny) return NULL;
    void *p = realloc(old, size);
    live += old == NULL && p != NULL;
    return p;
}

static void give_free(void *p) {
    if (p) --live;
    free(p);
}

#define malloc take_malloc
#define calloc take_calloc
#define realloc take_realloc
#define free give_free
#include SUBJECT

int main(void) {
    uint64_t result = UINT64_MAX;
    if (!KERNEL(17, 5, &result) || live) return 1;
    size_t sites = attempts;
    printf("complete %" PRIu64 " %zu %zu\n", result, sites, live);
    for (deny = 1; deny <= sites; ++deny) {
        attempts = 0;
        result = UINT64_MAX;
        if (KERNEL(17, 5, &result) || live) return 1;
        printf("refused %zu %zu %zu %" PRIu64 "\n", deny, attempts, live, result);
    }
    return 0;
}
