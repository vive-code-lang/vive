/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "linux_launch_actor.h"
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "unit.c"

int main(int argc, char **argv) {
    assert(argc == 3);
    const unsigned long n = strtoul(argv[1], NULL, 10);
    assert(n <= 261);
    const bool deny = strcmp(argv[2], "refuse") == 0;
    assert(deny || strcmp(argv[2], "admit") == 0);
    uint8_t backing[263] = {165};
    backing[n + 1] = 90;
    for (size_t i = 0; i < n; ++i) backing[i + 1] = (uint8_t)(37 * i + 11);
    uint64_t out = 777;
    launch_actor_begin(deny);
    const bool ok = vive_traverse(n ? backing + 1 : NULL, n, &out);
    const struct launch_observation l = launch_actor_read();
    printf("{\"ok\":%s,\"outputs\":[%" PRIu64 "],\"bytes\":[", ok ? "true" : "false", out);
    for (size_t i = 0; i < n; ++i) printf("%s%u", i ? "," : "", (unsigned)backing[i + 1]);
    printf("],\"canaries\":[%u,%u],\"launch\":[%u,%u,%u,%u,%u,%d]}\n",
           (unsigned)backing[0], (unsigned)backing[n + 1], l.attempts, l.starts,
           l.enters, l.returns, l.joins, l.create_status);
    return 0;
}
