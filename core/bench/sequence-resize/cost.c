#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_resize(uint64_t*, size_t, size_t, size_t, size_t, size_t, uint64_t, uint64_t, uint64_t*);
static uint64_t one_resize(size_t n, size_t cap, size_t pivot, size_t target, uint64_t method) {
    uint64_t *out = malloc((target + 2) * sizeof(*out));
    out[0] = out[target+1] = UINT64_MAX;
    uint64_t result = UINT64_MAX;
    assert(vive_resize(out+1, target*sizeof(*out), n, cap, pivot, target, 0, method, &result));
    uint64_t calls = method && target > n ? target-n : 0;
    assert(result == ((uint64_t)target << 32 | calls << 3 | 1));
    assert(out[0] == UINT64_MAX && out[target+1] == UINT64_MAX);
    uint64_t digest = result;
    for (size_t i = 0; i < target; ++i) {
        uint64_t expected = i < n ? i : method ? 50000 + i-n+1 : 60000;
        assert(out[i+1] == expected);
        digest = digest*257 + out[i+1];
    }
    free(out);
    return digest;
}

#ifndef VIVE_CLOCK
int main(int argc, char **argv) {
    assert(argc == 6);
    size_t n = strtoull(argv[1], 0, 10), cap = strtoull(argv[2], 0, 10);
    size_t pivot = strtoull(argv[3], 0, 10), target = strtoull(argv[4], 0, 10);
    uint64_t method = strtoull(argv[5], 0, 10);
    printf("%"PRIu64"\n", one_resize(n, cap, pivot, target, method));
}
#endif
