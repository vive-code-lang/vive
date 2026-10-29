#include "../owned-vector/owner_trace.h"
#include "unit.c"

enum { words = 24 };

int main(void) {
    uint64_t mode, shape, n, start, count_rows, gap, limit;
    int denied;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                 &mode, &shape, &n, &start, &count_rows, &gap, &limit, &denied) == 8) {
        uint64_t image[words + 2], result = UINT64_MAX;
        memset(image, 0xff, sizeof image);
        trace_begin(denied);
        bool ok = vive_words((uint8_t *)(image + 1), words * sizeof(uint64_t),
                             mode, shape, n, start, count_rows, gap, limit, &result);
        assert(!count && !n_events && image[0] == UINT64_MAX && image[words + 1] == UINT64_MAX);
        assert(ok ? result <= words : result == UINT64_MAX);
        unsigned length = ok ? (unsigned)result : 0;
        for (unsigned i = length; i < words; ++i) assert(image[i + 1] == UINT64_MAX);
        printf("%u %u", attempts, ok);
        if (ok) {
            printf(" %"PRIu64, result);
            for (unsigned i = 0; i < length; ++i) printf(" %"PRIu64, image[i + 1]);
        }
        putchar('\n');
    }
}
