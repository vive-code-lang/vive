/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static void *original;
static unsigned attempts, releases, deny;

static void *acquire(size_t bytes) {
    if (++attempts != 1 || bytes != sizeof(uint64_t)) abort();
    if (!deny) original = malloc(bytes);
    return original;
}

static void release(void *p) {
    if (!p) return;
    if (p != original) abort();
    ++releases;
    original = NULL;
    free(p);
}

#define VV_MALLOC acquire
#define VV_FREE release
#include "owner.c"

int main(void) {
    uint64_t n, gate, out = 123456789;
    if (scanf("%" SCNu64 " %" SCNu64 " %u", &n, &gate, &deny) != 3) return 2;
    int ok = vive_trial_owner(n, gate, &out);
    printf("{\"ok\":%d,\"out\":%" PRIu64 ",\"attempts\":%u,\"releases\":%u,\"live\":%d}\n",
           ok, out, attempts, releases, original != NULL);
    return 0;
}
