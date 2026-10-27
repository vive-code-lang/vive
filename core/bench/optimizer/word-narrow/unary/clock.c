#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_entry(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

enum { BANK = 256 };
static const uint64_t sentinel = UINT64_C(0xfedcba9876543210);
typedef struct {
    uint8_t bytes[40];
    size_t length;
    uint64_t pos, maximum, expected;
    bool valid;
} sample;
static sample bank[BANK];

static void make(sample *s, unsigned i, int mode) {
    s->pos = i % 8;
    s->length = 32;
    s->maximum = UINT64_MAX;
    if (mode == 3) mode = (i * 173u % 251u) % 4;
    unsigned zeros = mode == 0 ? i % 8 : 8 + i * 17 % 177;
    unsigned bit = s->pos + zeros;
    uint8_t *p = s->bytes + i % 4;
    p[bit / 8] = (uint8_t)(128u >> (bit % 8));
    if (mode == 2) s->length = bit / 8;
    if (mode == 3) s->maximum = zeros - 1;
    s->expected = sentinel;
    for (uint64_t j = 0; j <= s->maximum && s->pos + j < s->length * 8; ++j) {
        uint64_t k = s->pos + j;
        if (p[k / 8] & (128u >> (k % 8))) {
            s->valid = true;
            s->expected = j;
            break;
        }
    }
}

static uint64_t nanos(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC, &t) == 0);
    return (uint64_t)t.tv_sec * 1000000000u + t.tv_nsec;
}

int main(int argc, char **argv) {
    assert(argc == 3);
    int mode = atoi(argv[1]);
    unsigned calls = (unsigned)strtoul(argv[2], NULL, 10);
    uint64_t cycle = 0, tail = 0;
    for (unsigned i = 0; i < BANK; ++i) {
        sample *s = &bank[i];
        make(s, i, mode);
        uint64_t value = sentinel;
        bool ok = vive_entry(s->bytes + i % 4, s->length, s->pos, s->maximum, &value);
        assert(ok == s->valid && value == s->expected);
    }
    for (unsigned k = 0; k < BANK; ++k) {
        sample *s = &bank[(k * 173u) & (BANK - 1)];
        uint64_t value = s->expected + s->valid;
        cycle += value;
        if (k < calls % BANK) tail += value;
    }
    uint64_t digest = 0, start = nanos();
    for (unsigned k = 0; k < calls; ++k) {
        unsigned i = (k * 173u) & (BANK - 1);
        sample *s = &bank[i];
        uint64_t value = sentinel;
        bool ok = vive_entry(s->bytes + i % 4, s->length, s->pos, s->maximum, &value);
        digest += value + ok;
    }
    uint64_t elapsed = nanos() - start;
    assert(digest == (calls / BANK) * cycle + tail);
    printf("%" PRIu64 " %" PRIu64 "\n", elapsed, digest);
}
