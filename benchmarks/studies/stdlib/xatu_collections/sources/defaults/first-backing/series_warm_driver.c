#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_map_series(uint64_t, uint64_t, uint64_t, uint64_t *);
__attribute__((noinline)) bool xatu_series_measured(uint64_t n, uint64_t salt,
        uint64_t reserve, uint64_t *digest) {
    return vive_map_series(n, salt, reserve, digest);
}
int main(int argc, char **argv) {
    if (argc != 5) return 1;
    uint64_t n = strtoull(argv[1], NULL, 10);
    uint64_t salt = strtoull(argv[2], NULL, 10);
    uint64_t reserve = strtoull(argv[3], NULL, 10);
    uint64_t repetitions = strtoull(argv[4], NULL, 10);
    uint64_t digest = 0;
    if (!vive_map_series(n, salt, reserve, &digest)) return 2;
    for (uint64_t i = 0; i < repetitions; ++i) {
        if (!xatu_series_measured(n, salt, reserve, &digest)) return 2;
    }
    printf("%" PRIu64 "\n", digest);
}
