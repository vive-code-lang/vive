#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#ifdef PROFILE
#include <valgrind/callgrind.h>
#endif

static bool whole;

static void start(void) {
#ifdef PROFILE
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
#endif
}
static void stop(void) {
#ifdef PROFILE
    CALLGRIND_STOP_INSTRUMENTATION;
#endif
}
void tree_start(void) { if (!whole) start(); }
void tree_stop(void) { if (!whole) stop(); }

bool split_clock_begin(uint64_t mark) { (void)mark; tree_start(); return true; }
bool split_clock_end(uint64_t mark) { (void)mark; tree_stop(); return true; }

#ifdef ONLINE
extern bool vive_online(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#elif defined(PAGES)
extern bool vive_pages(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#else
extern bool vive_measure_map(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif

int main(void) {
    uint64_t n, q, shape, width, digest;
    whole = getenv("VIVE_PROFILE_WHOLE") != NULL;
#ifdef ONLINE
    uint64_t mode;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                 &n, &q, &shape, &width, &mode) == 5) {
        if (whole) start();
        bool ok = vive_online(n, q, shape, width, mode, &digest);
#else
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &n, &q, &shape, &width) == 4) {
        if (whole) start();
#ifdef PAGES
        bool ok = vive_pages(n, q, shape, width, &digest);
#else
        bool ok = vive_measure_map(n, q, shape, &digest);
#endif
#endif
        if (whole) stop();
        if (!ok) return 1;
        printf("%" PRIu64 "\n", digest);
    }
}
