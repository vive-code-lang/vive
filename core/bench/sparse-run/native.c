#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t cap, mask, first, stop, dest;
    int deny;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                 &cap, &mask, &first, &stop, &dest, &deny) == 6) {
        uint64_t image[10], result = UINT64_MAX;
        assert(cap <= 8);
        memset(image, 0xff, sizeof image);
        trace_begin(deny);
        bool ok = vive_shift((uint8_t *)(image + 1), cap * sizeof(uint64_t),
                             cap, mask, first, stop, dest, &result);
        assert(!count && image[0] == UINT64_MAX && image[cap + 1] == UINT64_MAX);
        printf("%u %"PRIu64" %u", ok, result, attempts);
        if (ok) for (size_t i = 0; i < cap; ++i) printf(" %"PRIu64, image[i + 1]);
        printf(" |");
        for (unsigned i = 0; i < n_events; ++i)
            printf(" %u:%"PRIu64, events[i].attempt, events[i].head);
        putchar('\n');
    }
}
