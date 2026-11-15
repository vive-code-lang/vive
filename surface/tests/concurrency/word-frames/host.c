/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "linux_launch_actor.h"
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Independently authored existing span pointer ABI; force-included on generated C. */
bool vive_span_bridge(const uint64_t *, size_t, uint64_t, uint64_t,
                      uint64_t *, uint64_t *, uint64_t *);

static bool word(const char *s, uint64_t *out) {
    if (!*s || *s == '-' || *s == '+') return false;
    char *end;
    errno = 0;
    unsigned long long value = strtoull(s, &end, 10);
    if (errno || *end || value > UINT64_MAX) return false;
    *out = (uint64_t)value;
    return true;
}
int main(int argc, char **argv) {
    uint64_t i, j, length;
    if (argc < 5 || (strcmp(argv[1], "admit") && strcmp(argv[1], "refuse")) ||
        !word(argv[2], &i) || !word(argv[3], &j) || !word(argv[4], &length) ||
        length > 64 || argc != 5 + (int)length) return 2;
    uint64_t backing[68];
    backing[0] = UINT64_C(987654301); backing[1] = UINT64_C(987654302);
    for (size_t k = 0; k < (size_t)length; ++k)
        if (!word(argv[5+k], &backing[2+k])) return 2;
    backing[2+length] = UINT64_C(987654303);
    backing[3+length] = UINT64_C(987654304);
    uint64_t code = UINT64_C(987654321), a = UINT64_C(987654322), b = UINT64_C(987654323);
    launch_actor_begin(strcmp(argv[1], "refuse") == 0);
    bool ok = vive_span_bridge(backing+2, (size_t)length, i, j, &code, &a, &b);
    struct launch_observation phases = launch_actor_read();
    bool canaries = backing[0] == UINT64_C(987654301) && backing[1] == UINT64_C(987654302) &&
        backing[2+length] == UINT64_C(987654303) && backing[3+length] == UINT64_C(987654304);
    printf("{\"ok\":%s,\"words\":[", ok ? "true" : "false");
    if (ok) printf("%" PRIu64 ",%" PRIu64 ",%" PRIu64, code, a, b);
    printf("],\"raw_words\":[%" PRIu64 ",%" PRIu64 ",%" PRIu64 "],\"backing\":[", code, a, b);
    for (size_t k = 0; k < (size_t)length+4; ++k)
        printf("%s%" PRIu64, k ? "," : "", backing[k]);
    printf("],\"canaries\":%s,\"phases\":[%u,%u,%u,%u,%u,%d]}\n",
           canaries ? "true" : "false", phases.attempts, phases.starts, phases.enters,
           phases.returns, phases.joins, phases.create_status);
    return 0;
}
