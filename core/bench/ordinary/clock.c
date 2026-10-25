#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern int __real_main(int argc, char **argv);

static uint64_t now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

/* Link-time clock around complete, unmodified program invocations. */
int __wrap_main(int argc, char **argv) {
    unsigned repeats = (unsigned)strtoul(getenv("WALK_REPEATS"), NULL, 10);
    uint64_t start = now();
    for (unsigned i = 0; i < repeats; ++i) {
        int result = __real_main(argc, argv);
        if (result) return result;
    }
    fflush(stdout);
    fprintf(stderr, "%" PRIu64 "\n", now() - start);
    return 0;
}
