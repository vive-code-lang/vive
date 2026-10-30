/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <inttypes.h>
#include <stdlib.h>
#include <stdio.h>

extern bool ENTRY(uint64_t, uint64_t *);

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    uint64_t seed = strtoull(argv[1], NULL, 10), word = ~seed;
    if (!ENTRY(seed, &word) || word != seed) return 1;
    printf("%" PRIu64 "\n", word);
    return 0;
}
