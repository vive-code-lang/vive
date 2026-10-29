#define _GNU_SOURCE
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_within(uint64_t*, size_t, size_t, size_t, size_t, size_t, uint64_t*);

static uint64_t one(size_t n, unsigned op) {
    size_t first, stop, cap;
    switch (op) {
    case 0: first = stop = n; cap = n; break;
    case 1: first = n/2; stop = first + (n != 0); cap = 2*n; break;
    case 2: first = n/4; stop = n-n/4; cap = 2*n; break;
    case 3: first = n/4; stop = n-n/4; cap = n; break;
    case 4: first = 0; stop = n; cap = n; break;
    default: abort();
    }
    size_t len = n + stop - first;
    uint64_t *out = malloc((len + 2) * sizeof(*out));
    out[0] = out[len+1] = UINT64_MAX;
    uint64_t result = UINT64_MAX;
    assert(vive_within(out+1, len*sizeof(*out), n, cap, first, stop, &result));
    assert(result == len && out[0] == UINT64_MAX && out[len+1] == UINT64_MAX);
    uint64_t digest = result;
    for (size_t i = 0; i < len; ++i) {
        uint64_t expected = i < n ? i : first + i - n;
        assert(out[i+1] == expected);
        digest = digest*257 + out[i+1];
    }
    free(out);
    return digest;
}

#ifdef WITHIN_CLOCK
static uint64_t started, elapsed;
static uint64_t now(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW, &t) == 0);
    return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec;
}
void within_start(void) { started = now(); }
void within_stop(void) { elapsed += now() - started; }
#endif

int main(int argc, char **argv) {
    assert(argc == 3 || argc == 4);
    size_t n = strtoull(argv[1], NULL, 10);
    unsigned op = strtoul(argv[2], NULL, 10);
    uint64_t calls = argc == 4 ? strtoull(argv[3], NULL, 10) : 1;
    uint64_t digest = 0;
    for (uint64_t i = 0; i < calls; ++i) digest += one(n, op);
#ifdef WITHIN_CLOCK
    printf("%"PRIu64" %"PRIu64"\n", digest, elapsed);
#else
    printf("%"PRIu64"\n", digest);
#endif
}
