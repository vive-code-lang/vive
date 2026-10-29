#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, order, mask, halt;
    int denied;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d", &n, &order, &mask, &halt, &denied) == 5) {
        size_t cap = 4*n+4;
        uint64_t *image = malloc((cap+2)*sizeof(*image));
        assert(image);
        memset(image, 0xff, (cap+2)*sizeof(*image));
        uint64_t result = UINT64_MAX;
        trace_begin(denied);
        bool ok = PROBE((uint8_t *)(image+1), cap*8, n, order, mask, halt, &result);
        assert(!count && image[0] == UINT64_MAX && image[cap+1] == UINT64_MAX);
        size_t used=0;
        while (used<cap && image[used+1]!=UINT64_MAX) ++used;
        assert(ok ? result==used : result==UINT64_MAX);
        for (size_t i=used+1;i<=cap;++i) assert(image[i]==UINT64_MAX);
        printf("%u %u", attempts, ok);
        for (size_t i=0;i<used;++i) printf(" %"PRIu64, image[i+1]);
#ifdef HELD
        printf(" |");
        for (unsigned i=0;i<n_events;++i) printf(" %u:%"PRIu64, events[i].attempt, events[i].head);
#endif
        putchar('\n');
        free(image);
    }
}
