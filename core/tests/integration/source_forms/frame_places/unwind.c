#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

/* setup stores each allocation ID in its first word. */
static void release(void *p) {
    if (p) printf("%" PRIu64 " ", *(uint64_t *)p);
    free(p);
}

#define VV_FREE release
#include "generated.c"

int main(void) {
    const unsigned inputs[] = {0, 1, 8};
    for (unsigned direct = 0; direct < 6; direct++)
        for (unsigned mode = 0; mode < 2; mode++)
            for (unsigned i = 0; i < 3; i++) {
                uint64_t result = 73;
                int ok = vive_run(inputs[i], mode, direct, &result);
                printf("%d %" PRIu64 "\n", ok, result);
            }
}
