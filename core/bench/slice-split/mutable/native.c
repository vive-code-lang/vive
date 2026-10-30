#include "../../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t a[10];
    while (scanf("%" SCNu64, &a[0]) == 1) {
        for (size_t i = 1; i < 10; ++i) assert(scanf("%" SCNu64, &a[i]) == 1);
        size_t n = a[0], steps = a[5];
        size_t length = 3 + steps + n + n * (steps + 1) + (n + 1) * steps;
        uint64_t *frame = calloc(length + 2, sizeof(*frame));
        assert(frame);
        frame[0] = frame[length + 1] = UINT64_MAX;
        uint64_t result = 0;
        trace_begin(a[9] == UINT64_MAX ? -1 : (int)a[9]);
        bool ok = vive_split((uint8_t *)(frame + 1), length * 8,
                             a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], &result);
        assert(!count && frame[0] == UINT64_MAX && frame[length + 1] == UINT64_MAX);
        printf("%u %" PRIu64 " %u", ok, result, attempts);
        for (size_t i = 1; i <= length; ++i) printf(" %" PRIu64, frame[i]);
        putchar('\n');
        free(frame);
    }
}
