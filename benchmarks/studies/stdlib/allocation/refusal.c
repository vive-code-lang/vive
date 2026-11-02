/* Deny a real glibc allocation beneath the same interposer as the release run.
   Only the checked entry may receive an injected allocator refusal. */
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include "alloc_audit.h"

extern bool KERNEL(uint64_t, uint64_t, uint64_t *);
extern void *__real___libc_malloc(size_t);
extern void *__real___libc_calloc(size_t, size_t);
extern void *__real___libc_realloc(void *, size_t);

static bool active;
static long denied, attempts;

static bool refuse(void) { return active && attempts++ == denied; }

void *__wrap___libc_malloc(size_t bytes) {
    return refuse() ? NULL : __real___libc_malloc(bytes);
}
void *__wrap___libc_calloc(size_t count, size_t bytes) {
    return refuse() ? NULL : __real___libc_calloc(count, bytes);
}
void *__wrap___libc_realloc(void *ptr, size_t bytes) {
    return refuse() ? NULL : __real___libc_realloc(ptr, bytes);
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    uint64_t n = strtoull(argv[1], NULL, 10), mode = strtoull(argv[2], NULL, 10);
    denied = strtol(argv[3], NULL, 10);
    uint64_t value = UINT64_MAX;
    allocation_audit_begin();
    active = true;
    bool ok = KERNEL(n, mode, &value);
    active = false;
    allocation_audit_end();
    if (!ok && value != UINT64_MAX) return 1;
    printf("%" PRIu64 " %u %ld\n", ok ? value : 0, ok, attempts);
    return 0;
}
