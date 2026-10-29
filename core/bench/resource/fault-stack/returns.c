#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static unsigned attempts, frees, deny;

static void *acquire(size_t bytes) {
    return attempts++ == deny ? NULL : malloc(bytes);
}

static void discharge(void *p) {
    if (p) ++frees;
    free(p);
}

#define VV_MALLOC acquire
#define VV_FREE discharge
#include "return_generated.c"

int main(void) {
    for (deny = 0; deny <= 3; ++deny) {
        attempts = frees = 0;
        uint64_t word = UINT64_MAX;
        bool ok = vive_return_custody(&word);
        if (attempts != (deny < 3 ? deny + 1 : 3) || frees != deny) abort();
        if (!ok && word != UINT64_MAX) abort();
        printf("%u %s %llu\n", deny, ok ? "ok" : "err", (unsigned long long)word);
    }
}
