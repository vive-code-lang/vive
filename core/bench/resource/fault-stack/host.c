#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Each acquire either returns a fresh pointer or declines that allocation. */
static void *blocks[64];
static unsigned attempts, live, deny, returned[64], releases;

static void *acquire(size_t bytes) {
    if (attempts++ == deny) return NULL;
    if (bytes != sizeof(uint64_t) || live >= 64) abort();
    void *p = malloc(bytes);
    if (!p) abort();
    blocks[live++] = p;
    return p;
}

static void discharge(void *p) {
    if (!p) return;
    if (!live || p != blocks[live - 1]) abort();
    returned[releases++] = --live;
    free(p);
}

#define VV_MALLOC acquire
#define VV_FREE discharge
#include "generated.c"

int main(void) {
    const unsigned depths[] = {0, 2, 7, 31};
    for (size_t d = 0; d < sizeof depths / sizeof *depths; ++d) {
        unsigned depth = depths[d], needed = 2 * (depth + 1);
        for (unsigned crash = 0; crash <= 1; ++crash)
            for (unsigned length = 0; length <= 1; ++length)
                for (deny = 0; deny <= needed; ++deny) {
                    attempts = live = releases = 0;
                    uint8_t mark = 49;
                    if (vive_fault_stack(depth, crash, &mark, length) || live || releases != deny) abort();
                    printf("%u %u %u %u %u %u ", depth, crash, length, deny, attempts, mark);
                    for (unsigned i = 0; i < releases; ++i) printf("%s%u", i ? "," : "", returned[i]);
                    putchar('\n');
                }
    }
}
