#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/callgrind.h>

bool vive_sort_case(uint64_t n, uint64_t cut, uint64_t reverse, uint64_t shape, uint64_t *digest);

bool sort_clock_begin(uint64_t cut) {
    (void)cut;
    CALLGRIND_START_INSTRUMENTATION;
    return true;
}

bool sort_clock_end(uint64_t cut) {
    (void)cut;
    CALLGRIND_STOP_INSTRUMENTATION;
    return true;
}

int main(int argc, char **argv) {
    if (argc != 7) return 2;
    uint64_t digest;
    if (!vive_sort_case(strtoull(argv[2], NULL, 10), strtoull(argv[3], NULL, 10),
                        strtoull(argv[5], NULL, 10), strtoull(argv[4], NULL, 10), &digest)) return 1;
    printf("%" PRIu64 "\n", digest);
    return 0;
}
