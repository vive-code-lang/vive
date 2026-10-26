#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

bool bench_call(const uint64_t *, size_t, uint64_t, uint64_t *);
#ifdef AUDIT
void allocation_audit_begin(void);
void allocation_audit_end(void);
#endif

static uint64_t now(void) {
    struct timespec ts;
    assert(clock_gettime(CLOCK_MONOTONIC, &ts) == 0);
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

static uint64_t next(uint64_t *state) {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    return *state;
}

int main(int argc, char **argv) {
    assert(argc == 4);
    size_t kind = strtoull(argv[1], NULL, 10), n = strtoull(argv[2], NULL, 10);
    size_t repeats = strtoull(argv[3], NULL, 10);
    uint64_t *sorted = malloc((n + 2) * sizeof *sorted);
    assert(sorted);
    for (size_t i = 0; i < n; ++i) sorted[i + 1] = (i / 3) * 2;
    uint64_t frames[1024][5], keys[1024], state = 82733;
    for (size_t i = 0; i < 1024; ++i) {
        for (size_t j = 0; j < 5; ++j) {
            uint64_t r = next(&state);
            frames[i][j] = r & 7;
            if ((r & 31) == 31) frames[i][j] = UINT64_MAX;
        }
        keys[i] = next(&state) % (2 * (n / 3 + 1));
    }
    uint64_t digest = 0;
#ifdef AUDIT
    allocation_audit_begin();
#endif
    uint64_t start = now();
    for (size_t i = 0; i < repeats; ++i) {
        size_t slot = i & 1023;
        const uint64_t *words = kind < 2 ? frames[slot] : sorted + 1;
        uint64_t out = UINT64_MAX;
        bool ok = bench_call(words, n, keys[slot], &out);
        digest = digest * 33 + out + (uint64_t)ok * 17;
    }
    uint64_t elapsed = now() - start;
#ifdef AUDIT
    allocation_audit_end();
#endif
    free(sorted);
    printf("%" PRIu64 " %" PRIu64 "\n", elapsed, digest);
}
