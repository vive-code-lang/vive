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

#ifdef VALUE_ROOT
#include "vive_entry.h"
#else
extern bool vive_pointer(const uint64_t *, size_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *);
#endif

static bool word(const char *s, uint64_t *out) {
    if (!*s || (s[0] == '0' && s[1])) return false;
    for (const char *p = s; *p; ++p) if (*p < '0' || *p > '9') return false;
    char *end;
    errno = 0;
    unsigned long long value = strtoull(s, &end, 10);
    if (errno || *end || value > UINT64_MAX) return false;
    *out = (uint64_t)value;
    return true;
}
int main(int argc, char **argv) {
    uint64_t n, m, guard, length;
    if (argc < 6 || (strcmp(argv[1], "admit") && strcmp(argv[1], "refuse")) ||
        !word(argv[2], &n) || !word(argv[3], &m) || !word(argv[4], &guard) || !word(argv[5], &length) ||
        length > 64 || argc != 6 + (int)length) return 2;
    uint64_t backing[68];
    backing[0] = UINT64_C(987654301); backing[1] = UINT64_C(987654302);
    for (size_t k = 0; k < (size_t)length; ++k)
        if (!word(argv[6+k], &backing[2+k])) return 2;
    backing[2+length] = UINT64_C(987654303);
    backing[3+length] = UINT64_C(987654304);
    launch_actor_begin(strcmp(argv[1], "refuse") == 0);
#ifdef VALUE_ROOT
    struct vive_entry_result result = vive_entry(backing+2, (size_t)length, n, m, guard);
    bool ok = result.ok;
    uint64_t tag = result.out_v0, payload = result.out_v1;
#else
    uint64_t tag = UINT64_C(987654321), payload = UINT64_C(987654322);
    bool ok = vive_pointer(backing+2, (size_t)length, n, m, guard, &tag, &payload);
#endif
    struct launch_observation phases = launch_actor_read();
    bool canaries = backing[0] == UINT64_C(987654301) && backing[1] == UINT64_C(987654302) &&
        backing[2+length] == UINT64_C(987654303) && backing[3+length] == UINT64_C(987654304);
    printf("{\"ok\":%s,\"raw_words\":[%" PRIu64 ",%" PRIu64 "],\"backing\":[",
           ok ? "true" : "false", tag, payload);
    for (size_t k = 0; k < (size_t)length+4; ++k)
        printf("%s%" PRIu64, k ? "," : "", backing[k]);
    printf("],\"canaries\":%s,\"phase_events\":[%u,%u,%u,%u,%u,%d]}\n",
           canaries ? "true" : "false", phases.attempts, phases.starts, phases.enters,
           phases.returns, phases.joins, phases.create_status);
    return 0;
}
