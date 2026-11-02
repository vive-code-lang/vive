#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>
#ifdef PROFILE
#include <valgrind/callgrind.h>
#endif

void tree_start(void) {
#ifdef PROFILE
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
#endif
}
void tree_stop(void) {
#ifdef PROFILE
    CALLGRIND_STOP_INSTRUMENTATION;
#endif
}
bool split_clock_begin(uint64_t mark) { (void)mark; tree_start(); return true; }
bool split_clock_end(uint64_t mark) { (void)mark; tree_stop(); return true; }

#ifdef PAGES
extern bool vive_pages(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#else
extern bool vive_measure_map(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif

int main(void) {
    uint64_t n, q, shape, width, digest;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &n, &q, &shape, &width) == 4) {
#ifdef PAGES
        bool ok = vive_pages(n, q, shape, width, &digest);
#else
        bool ok = vive_measure_map(n, q, shape, &digest);
#endif
        if (!ok) return 1;
        printf("%" PRIu64 "\n", digest);
    }
}
