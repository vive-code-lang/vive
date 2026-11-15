/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "linux_launch_actor.h"
#include "vive_entry.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc != 8) return 2;
    uint64_t words[6];
    for (int i = 0; i < 6; ++i) words[i] = strtoull(argv[i + 2], NULL, 10);
    launch_actor_begin(strcmp(argv[1], "refuse") == 0);
    struct vive_entry_result result = vive_entry(words[0], words[1], words[2], words[3], words[4], words[5]);
    struct launch_observation seen = launch_actor_read();
    if (!result.ok) return 1;
    uint64_t tag = result.out_v0, mask = result.out_v1;
    unsigned error = 0;
    if (tag) error = 3;
    else if (!(mask & 1)) error = 1;
    else if (!(mask & 2)) error = 2;
    printf("%"PRIu64 " %"PRIu64 " %u %u %u %u %u %u %u %d\n", tag, mask,
           error != 0, error ? error : 2, seen.attempts, seen.starts, seen.enters,
           seen.returns, seen.joins, seen.create_status);
}
