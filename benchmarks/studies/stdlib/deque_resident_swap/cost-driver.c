#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool KERNEL(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

int main(int argc, char **argv) {
    uint64_t n, q, shape, reverse, result;
    if (argc == 5) {
        n = strtoull(argv[1], NULL, 10);
        q = strtoull(argv[2], NULL, 10);
        shape = strtoull(argv[3], NULL, 10);
        reverse = strtoull(argv[4], NULL, 10);
        if (!KERNEL(n, q, shape, reverse, &result)) return 1;
        printf("%" PRIu64 "\n", result);
        return 0;
    }
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &n, &q, &shape, &reverse) == 4) {
        if (!KERNEL(n, q, shape, reverse, &result)) return 1;
        printf("%" PRIu64 "\n", result);
    }
    return 0;
}
