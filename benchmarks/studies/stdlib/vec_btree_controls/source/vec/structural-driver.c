#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>

extern bool KERNEL(uint64_t n, uint64_t mode, uint64_t *answer);

static int visit(uint64_t n, uint64_t mode) {
    uint64_t answer;
    if (!KERNEL(n, mode, &answer)) return 1;
    printf("%" PRIu64 "\n", answer);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 3) return visit(strtoull(argv[1], NULL, 10), strtoull(argv[2], NULL, 10));
    uint64_t n, mode;
    while (scanf("%" SCNu64 " %" SCNu64, &n, &mode) == 2)
        if (visit(n, mode)) return 1;
    return 0;
}
