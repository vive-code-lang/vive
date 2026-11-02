#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_storage_work(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t *);

int main(int argc, char **argv) {
    if (argc != 8) return 2;
    uint64_t args[7];
    for (int arg = 0; arg < 7; ++arg) args[arg] = strtoull(argv[arg+1], NULL, 10);
    size_t n = args[0];
    uint8_t *input = malloc(n ? n : 1);
    assert(input);
    for (size_t i = 0; i < n; ++i) input[i] = 'a' + i % 26;
    uint64_t result;
    assert(vive_storage_work(input, n, args[1], args[2], args[3], args[4], args[5], args[6], &result));
    printf("%" PRIu64 "\n", result);
    free(input);
}
