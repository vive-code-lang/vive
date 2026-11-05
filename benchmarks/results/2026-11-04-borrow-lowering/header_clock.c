#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef bool (*reader)(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_before(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_after(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

enum { width = 4096, calls = 1000000 };
static uint8_t data[width + 7];

static uint64_t nanos(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (uint64_t)now.tv_sec * 1000000000 + now.tv_nsec;
}

static uint64_t sample(reader read_field, unsigned seed, uint64_t expected) {
    uint64_t sum = 0;
    uint64_t start = nanos();
    for (unsigned i = 0; i < calls; ++i) {
        uint64_t out;
        unsigned offset = (i * 197 + seed) & (width - 1);
        if (!read_field(data, sizeof(data), offset, seed + i, &out)) abort();
        sum += out;
    }
    uint64_t elapsed = nanos() - start;
    if (sum != expected) abort();
    return elapsed;
}

int main(void) {
    for (unsigned i = 0; i < sizeof(data); ++i) data[i] = (i * 41u) ^ (i >> 3);
    for (unsigned block = 0; block < 33; ++block) {
        unsigned seed = block * 331 + 13;
        uint64_t expected = 0;
        for (unsigned i = 0; i < calls; ++i) {
            unsigned offset = (i * 197 + seed) & (width - 1);
            unsigned field = ((data[offset + 5] << 4) | (data[offset + 6] >> 4)) & 255;
            expected += field ^ (seed + i);
        }
        uint64_t before, after;
        if (block & 1) {
            before = sample(vive_before, seed, expected);
            after = sample(vive_after, seed, expected);
        } else {
            after = sample(vive_after, seed, expected);
            before = sample(vive_before, seed, expected);
        }
        if (block) printf("%u %llu %llu\n", seed, (unsigned long long)before, (unsigned long long)after);
    }
}
