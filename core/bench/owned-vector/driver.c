#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#ifdef PREPARE
extern bool PREPARE(uint64_t n, uint64_t mode);
#endif

extern bool KERNEL(uint64_t n, uint64_t reserved, uint64_t *result);
#if OWNED_ALLOC_AUDIT
void allocation_audit_begin(void);
void allocation_audit_end(void);
#endif

static uint64_t now(void) {
    struct timespec value;
    if (clock_gettime(CLOCK_MONOTONIC, &value)) abort();
    return (uint64_t)value.tv_sec * 1000000000 + value.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    uint64_t n = strtoull(argv[1], NULL, 10);
    uint64_t reserved = strtoull(argv[2], NULL, 10);
    uint64_t repeats = strtoull(argv[3], NULL, 10);
    if (!repeats) return 2;
#ifdef PREPARE
    if (!PREPARE(n, reserved)) return 2;
#endif
    uint64_t digest_sum = 0;
#if OWNED_ALLOC_AUDIT
    allocation_audit_begin();
#endif
    uint64_t start = now();
    for (uint64_t i = 0; i < repeats; ++i) {
        uint64_t digest;
        if (!KERNEL(n, reserved, &digest)) return 1;
        digest_sum += digest;
    }
    uint64_t elapsed = now() - start;
#if OWNED_ALLOC_AUDIT
    allocation_audit_end();
#endif
    printf("%" PRIu64 " %" PRIu64 "\n", digest_sum, elapsed);
}
