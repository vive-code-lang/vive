#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int attempts, denial, live;
static size_t widths[2];
static void *allocate(size_t count, size_t size) {
    assert(attempts < 2);
    widths[attempts] = count * size;
    if (attempts++ == denial) return NULL;
    ++live;
    return calloc(count, size);
}
static void release(void *p) {
    if (p) --live;
    free(p);
}
#define VV_CALLOC allocate
#define VV_FREE release
#include "pair.c"

extern bool vive_prefix_map(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);

static size_t decode(const char *hex, uint8_t **out) {
    size_t n = hex[0] == '-' ? 0 : strlen(hex) / 2;
    *out = malloc(n ? n : 1);
    for (size_t i = 0; i < n; ++i) {
        unsigned b;
        assert(sscanf(hex+2*i, "%2x", &b) == 1);
        (*out)[i] = (uint8_t)b;
    }
    return n;
}

int main(void) {
    unsigned kind, ok;
    uint64_t a, an, b, bn, expected, result;
    size_t w0, w1;
    char *keys = malloc(16384), *prefix = malloc(2048);
    unsigned total = 0;
    while (scanf("%u%16383s%2047s %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d %u %" SCNu64 " %zu %zu",
                 &kind, keys, prefix, &a, &an, &b, &bn, &denial, &ok, &expected, &w0, &w1) == 12) {
        uint8_t *data, *pre;
        size_t n = decode(keys, &data), p = decode(prefix, &pre);
        bool actual;
        result = 0;
        if (kind == 0) {
            widths[0] = widths[1] = 0;
            attempts = 0;
            actual = vive_packed_case(data, n, a, an, b, bn, &result);
            assert(live == 0 && widths[0] == w0 && widths[1] == w1);
        } else {
            actual = vive_prefix_map(data, n, pre, p, a, &result);
        }
        if (actual != ok || (ok && result != expected)) {
            fprintf(stderr, "case %u got status %u digest %" PRIu64 "\n", total, actual, result);
            return 1;
        }
        free(pre);
        free(data);
        ++total;
    }
    printf("%u\n", total);
    free(prefix);
    free(keys);
}
