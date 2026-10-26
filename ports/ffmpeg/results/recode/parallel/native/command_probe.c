/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Independent process-level test of two simultaneous closed launch contexts. */
#define _POSIX_C_SOURCE 200809L
#include <fcntl.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include "host.h"

bool vive_parallel_decode(uint64_t, uint64_t, uint64_t *);
bool vive_parallel_encode(uint64_t, uint64_t *, uint64_t *);

static int descriptors(void)
{
    int open = 0;
    for (int i = 0; i < 1024; ++i)
        open += fcntl(i, F_GETFD) >= 0;
    return open;
}

static bool unbound(void)
{
    const uint64_t sentinel = UINT64_C(0x1234fefa);
    uint64_t f = sentinel, p = sentinel;
    return !vive_parallel_decode(0, 3, &f) && f == sentinel &&
           !vive_parallel_encode(0, &f, &p) && f == sentinel && p == sentinel &&
           !vive_parallel_decode(7, 3, &f) && f == sentinel &&
           !vive_parallel_encode(7, &f, &p) && f == sentinel && p == sentinel;
}

struct Work { const char *src, *dst; uint64_t limit; bool ok; };

static void *run(void *arg)
{
    struct Work *w = arg;
    w->ok = unbound();
    for (int i = 0; i < 8 && w->ok; ++i) {
        w->ok = !vr_run_command(w->src, w->dst, true, true, 1, w->limit) &&
                 vr_run_command(w->src, w->src, true, true, 1, w->limit) &&
                 unbound();
    }
    return NULL;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    int before = descriptors();
    struct Work a = {argv[1], argv[2], 4, false}, b = {argv[3], argv[4], 2, false};
    pthread_t sibling;
    if (pthread_create(&sibling, NULL, run, &a)) return 2;
    run(&b);
    if (pthread_join(sibling, NULL)) return 2;
    int after = descriptors();
    printf("jobs=32 success=16 aliased_refusal=16 before_fd=%d after_fd=%d roles=%d/%d\n",
           before, after, a.ok, b.ok);
    return !(a.ok && b.ok && before == after && unbound());
}
