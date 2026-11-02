/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef QUERY_HEAP
#include "alloc_audit.h"
#endif

struct fixture;
extern struct fixture *state_make(uint64_t n, uint64_t mode);
extern bool state_query(const struct fixture *, uint64_t mode, uint64_t *digest);
extern void state_drop(struct fixture *);

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    uint64_t n = strtoull(argv[1], NULL, 10);
    uint64_t mode = strtoull(argv[2], NULL, 10);
    uint64_t repeats = strtoull(argv[3], NULL, 10);
    struct fixture *state = state_make(n, mode);
    if (!state || !repeats) return 2;
    uint64_t sum = 0;
    bool accepted = true;
#ifdef QUERY_HEAP
    struct allocation_heap before = allocation_audit_heap();
    allocation_audit_begin();
#endif
    for (uint64_t i = 0; i < repeats; ++i) {
        uint64_t digest;
        accepted = state_query(state, mode, &digest);
        if (!accepted) break;
        sum += digest;
    }
#ifdef QUERY_HEAP
    struct allocation_heap after = allocation_audit_heap();
    allocation_audit_end();
#endif
    state_drop(state);
    if (!accepted) return 3;
    printf("%"PRIu64, sum);
#ifdef QUERY_HEAP
    printf(" %"PRId64" %"PRId64" %"PRId64" %zu %zu",
           (int64_t)after.live_blocks - (int64_t)before.live_blocks,
           (int64_t)after.live_requested_bytes - (int64_t)before.live_requested_bytes,
           (int64_t)after.live_usable_bytes - (int64_t)before.live_usable_bytes,
           after.total_requested_bytes - before.total_requested_bytes,
           after.peak_requested_bytes - before.peak_requested_bytes);
#endif
    putchar('\n');
    return 0;
}
