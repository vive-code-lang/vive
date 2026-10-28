#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

bool vive_retire_observe(uint64_t, uint64_t *, uint64_t *);

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    char *end;
    uint64_t generation = strtoull(argv[1], &end, 10);
    if (*end) return 2;
    uint64_t tag = 777, value = 888;
    bool ok = vive_retire_observe(generation, &tag, &value);
    printf("{\"ok\":%s,\"words\":[%" PRIu64 ",%" PRIu64 "]}\n",
           ok ? "true" : "false", tag, value);
    return 0;
}
