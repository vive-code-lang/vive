/* Common application clock and dataset loader for both paired binaries. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "vive.h"

typedef struct {
    size_t length;
    uint8_t *allocation;
    uint8_t *data;
} Input;

static uint64_t mix(uint64_t digest, uint64_t word) {
    return (digest ^ word) * UINT64_C(1099511628211);
}

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(2);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static Input read_input(const char *name) {
    FILE *file = fopen(name, "rb");
    if (!file || fseek(file, 0, SEEK_END)) exit(2);
    long n = ftell(file);
    if (n < 0 || fseek(file, 0, SEEK_SET)) exit(2);
    /* One aligned guard word before and after the caller's view. */
    Input input = {.length=(size_t)n, .allocation=malloc((size_t)n + 16)};
    if (!input.allocation) exit(2);
    memset(input.allocation, 0xa5, input.length + 16);
    input.data = input.allocation + 8;
    if (fread(input.data, 1, input.length, file) != input.length || fclose(file)) exit(2);
    return input;
}

static uint64_t digest_input(Input input) {
    uint64_t d = 0;
    for (size_t i = 0; i < input.length + 16; i++) d = mix(d, input.allocation[i]);
    return d;
}

static uint64_t work(Input input, int route);
static int controls(void);

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "start")) return 0;
    if (argc == 2 && !strcmp(argv[1], "check")) return controls();
    if (argc != 5) return 2;
    Input input = read_input(argv[1]);
    int route = atoi(argv[2]);
    unsigned rounds = (unsigned)strtoul(argv[3], NULL, 10);
    uint64_t expected = strtoull(argv[4], NULL, 10);
    uint64_t before = digest_input(input);
    /* Check the actual result each round only after timing. */
    uint64_t *observations = calloc(rounds, sizeof *observations);
    if (!observations || !rounds) return 2;
    uint64_t start = now();
    for (unsigned i=0; i<rounds; i++) observations[i] = work(input, route);
    uint64_t elapsed = now() - start;
    for (unsigned i=0; i<rounds; i++) if (observations[i] != expected) {
        fprintf(stderr, "observed=%" PRIu64 " expected=%" PRIu64 "\n", observations[i], expected);
        return 1;
    }
    if (digest_input(input) != before) return 1;
    printf("%" PRIu64 " %" PRIu64 "\n", elapsed, observations[rounds-1]);
    free(observations);
    free(input.allocation);
    return 0;
}
