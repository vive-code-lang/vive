#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_cleanup(uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    uint64_t inputs[4];
    for (int i = 0; i < 4; ++i) inputs[i] = strtoull(argv[i + 1], NULL, 10);
    uint64_t tag = 91, primary = 92, secondary = 93, trace = 94, closes = 95;
    bool ok = vive_cleanup(inputs[0], inputs[1], inputs[2], inputs[3],
                           &tag, &primary, &secondary, &trace, &closes);
    if (!ok) return 3;
    printf("[%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 "]\n",
           tag, primary, secondary, trace, closes);
    return 0;
}
