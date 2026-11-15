/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "linux_launch_actor.h"
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef VALUE_ROOT
#include "vive_entry.h"
#else
extern bool vive_pointer(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *);
#endif

int main(int argc, char **argv) {
    if (argc != 6 || (strcmp(argv[1], "admit") && strcmp(argv[1], "refuse"))) return 2;
    size_t digits = strlen(argv[2]), count = digits / 2;
    if (digits % 2 || count > 4096) return 2;
    uint8_t *backing = malloc(count + 4);
    if (!backing) return 3;
    backing[0] = 161; backing[1] = 162;
    backing[count + 2] = 177; backing[count + 3] = 178;
    for (size_t i = 0; i < count; ++i) {
        char pair[3] = {argv[2][2*i], argv[2][2*i+1], 0}, *end;
        unsigned long value = strtoul(pair, &end, 16);
        if (*end || value > 255) { free(backing); return 2; }
        backing[i + 2] = (uint8_t)value;
    }
    const uint8_t *input = backing + 2;
    uint64_t n = strtoull(argv[3], NULL, 10), m = strtoull(argv[4], NULL, 10);
    uint64_t guard = strtoull(argv[5], NULL, 10);
    launch_actor_begin(strcmp(argv[1], "refuse") == 0);
#ifdef VALUE_ROOT
    struct vive_entry_result result = vive_entry(input, count, n, m, guard);
    bool ok = result.ok;
    uint64_t tag = result.out_v0, payload = result.out_v1;
#else
    uint64_t tag = 987654321, payload = 987654322;
    bool ok = vive_pointer(input, count, n, m, guard, &tag, &payload);
#endif
    struct launch_observation threads = launch_actor_read();
    printf("{\"ok\":%s,\"raw_words\":[%" PRIu64 ",%" PRIu64 "],\"bytes\":[",
           ok ? "true" : "false", tag, payload);
    for (size_t i = 0; i < count; ++i) printf("%s%u", i ? "," : "", (unsigned)input[i]);
    printf("],\"canaries\":{\"prefix\":[%u,%u],\"suffix\":[%u,%u]},"
           "\"phase_events\":[%u,%u,%u,%u,%u,%d]}\n",
           (unsigned)backing[0], (unsigned)backing[1],
           (unsigned)backing[count + 2], (unsigned)backing[count + 3],
           threads.attempts, threads.starts, threads.enters, threads.returns,
           threads.joins, threads.create_status);
    free(backing);
    return 0;
}
