/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *original;
static unsigned attempts, releases, live, deny;
static size_t requested_bytes, copy_bytes;

static void *acquire(size_t bytes) {
    ++attempts;
    requested_bytes += bytes;
    void *p = deny ? NULL : malloc(bytes);
    if (attempts == 1) original = p;
    if (p) ++live;
    return p;
}

static void release(void *p) {
    if (!p) return;
    /* A second request already fails the budget. Leave its count observable. */
    if (attempts == 1 && p != original) abort();
    if (p == original) original = NULL;
    ++releases;
    --live;
    free(p);
}

/* Count explicit calls in the exported unit, including the headers'
   (memcpy)(...) spelling. This is not machine-level traffic. */
static void *observed_copy(void *dst, const void *src, size_t bytes) {
    copy_bytes += bytes;
    return memcpy(dst, src, bytes);
}

static void *observed_move(void *dst, const void *src, size_t bytes) {
    copy_bytes += bytes;
    return memmove(dst, src, bytes);
}

#define VV_MALLOC acquire
#define VV_FREE release
#undef memcpy
#undef memmove
#define memcpy observed_copy
#define memmove observed_move
#include "owner.c"
#undef memcpy
#undef memmove

int main(void) {
    uint64_t n, gate, out = 123456789;
    if (scanf("%" SCNu64 " %" SCNu64 " %u", &n, &gate, &deny) != 3) return 2;
    int ok = vive_trial_owner(n, gate, &out);
    printf("{\"ok\":%d,\"out\":%" PRIu64 ",\"attempts\":%u,\"releases\":%u,\"live\":%u,"
           "\"requested_bytes\":%zu,\"copy_bytes\":%zu}\n",
           ok, out, attempts, releases, live, requested_bytes, copy_bytes);
    return 0;
}
