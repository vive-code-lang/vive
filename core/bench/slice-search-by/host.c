#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

extern bool vive_search_trace(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

int main(void) {
    uint64_t n, needle, mode, ordinal, result;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &n, &needle, &mode, &ordinal) == 4) {
        if (!vive_search_trace(n, needle, mode, ordinal, &result)) return 1;
        printf("%" PRIu64 "\n", result);
    }
}
