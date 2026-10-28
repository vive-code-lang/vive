#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>

bool vive_group_trace(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

int main(void) {
    uint64_t n, mode, schedule, ordinal, out;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &n, &mode, &schedule, &ordinal) == 4) {
        if (!vive_group_trace(n, mode, schedule, ordinal, &out)) return 1;
        printf("%" PRIu64 "\n", out);
    }
}
