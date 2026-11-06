/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>

static unsigned mode, calls;
static uint64_t seen[3];
bool vive_loop(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

#if VIVE_R2_INPUT_WORDS == 1
bool vive_r2_entry(uint64_t a, uint64_t *first, uint64_t *second) {
#elif VIVE_R2_INPUT_WORDS == 2
bool vive_r2_entry(uint64_t a, uint64_t b, uint64_t *first, uint64_t *second) {
#else
bool vive_r2_entry(uint64_t a, uint64_t b, uint64_t c, uint64_t *first, uint64_t *second) {
#endif
    calls++;
    if (mode >= 4) fputs("invalid-padding-entered-callee\n", stderr);
    seen[0] = a;
#if VIVE_R2_INPUT_WORDS >= 2
    seen[1] = b;
#endif
#if VIVE_R2_INPUT_WORDS == 3
    seen[2] = c;
#endif
    if (mode == 1) return false;
    if (mode == 2) { *first = 77; return false; }
    *first = 7;
    if (mode != 3) *second = 9;
    return true;
}

int main(int argc, char **argv) {
    struct rlimit no_core = {0, 0};
    if (setrlimit(RLIMIT_CORE, &no_core) || argc != 2) return 64;
    mode = (unsigned)strtoul(argv[1], NULL, 10);
    uint64_t a = 11, b = 0, c = 0, out[3] = {91, 92, 93};
#if VIVE_R2_INPUT_WORDS >= 2
    b = 22;
#endif
#if VIVE_R2_INPUT_WORDS == 3
    c = 33;
#endif
    if (mode == 4) b = 99;
    if (mode == 5) c = 99;
    bool ok = vive_loop(a, b, c, &out[0], &out[1], &out[2]);
    printf("{\"ok\":%s,\"calls\":%u,\"inputs\":[%" PRIu64 ",%" PRIu64 ",%" PRIu64
           "],\"outputs\":[%" PRIu64 ",%" PRIu64 ",%" PRIu64 "]}\n",
           ok ? "true" : "false", calls, seen[0], seen[1], seen[2], out[0], out[1], out[2]);
}
