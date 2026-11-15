/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "linux_launch_actor.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#ifdef VALUE_ROOT
#include "vive_entry.h"
#else
extern bool vive_pointer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif

int main(int argc, char **argv) {
    if (argc != 8) return 2;
    if (strcmp(argv[1], "admit") && strcmp(argv[1], "refuse")) return 2;
    launch_actor_begin(strcmp(argv[1], "refuse") == 0);
    uint64_t n = strtoull(argv[2], NULL, 10), m = strtoull(argv[3], NULL, 10);
    uint64_t seed = strtoull(argv[4], NULL, 10);
    uint64_t policy = strtoull(argv[5], NULL, 10), flag = strtoull(argv[6], NULL, 10);
    uint64_t guard = strtoull(argv[7], NULL, 10);
#ifdef VALUE_ROOT
    struct vive_entry_result result = vive_entry(n, m, seed, policy, flag, guard);
    bool ok = result.ok;
    uint64_t tag = result.out_v0, payload = result.out_v1;
#else
    uint64_t tag = 987654321, payload = 987654322;
    bool ok = vive_pointer(n, m, seed, policy, flag, guard, &tag, &payload);
#endif
    struct launch_observation threads = launch_actor_read();
    printf("%u %" PRIu64 " %" PRIu64 " %u %u %u %u %u %d\n",
           (unsigned)ok, tag, payload, threads.attempts, threads.starts,
           threads.enters, threads.returns, threads.joins, threads.create_status);
}
