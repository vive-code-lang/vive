#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/callgrind.h>

#ifdef HEAP_STOCK
#define HEAP_FUNC rust_heap_iter
#else
#define HEAP_FUNC vive_heap_iter
#endif
extern bool HEAP_FUNC(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

int main(int argc, char **argv) {
    assert(argc == 5);
    uint64_t n = strtoull(argv[1], 0, 10), plan = strtoull(argv[2], 0, 10);
    uint64_t fork = strtoull(argv[3], 0, 10), rank = strtoull(argv[4], 0, 10), word = 0;
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    bool ok = HEAP_FUNC(n, plan, fork, rank, &word);
    CALLGRIND_STOP_INSTRUMENTATION;
    assert(ok);
    printf("%" PRIu64 "\n", word);
    return 0;
}
