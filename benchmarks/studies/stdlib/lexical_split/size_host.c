#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

bool vive_shift(uint64_t mid, uint64_t left, uint64_t right, uint64_t selector, uint64_t *out);

int main(void) {
    uint64_t mid, left, right, selector, result;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                 &mid, &left, &right, &selector) == 4) {
        if (!vive_shift(mid, left, right, selector, &result)) return 1;
        printf("%" PRIu64 "\n", result);
    }
    return 0;
}
