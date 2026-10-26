/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Inject the impossible POSIX join errno while the decoder still uses its
   launch context. This executable is a boundary test; FFmpeg and both
   generated worker callbacks are real. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include "host.h"
void vp_unbind_decoder_command(void);

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
static bool attempted;
static atomic_bool released;

int probe_join(pthread_t thread, void **result)
{
    (void)thread; (void)result;
    pthread_mutex_lock(&lock);
    attempted = true;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
    return EINVAL;
}

void probe_unbind(void)
{
    pthread_mutex_lock(&lock);
    while (!attempted) pthread_cond_wait(&changed, &lock);
    pthread_mutex_unlock(&lock);
    vp_unbind_decoder_command();
    atomic_store(&released, true);
}

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    int rc = vr_run_command(argv[1], argv[2], true, true, 1, 4);
    bool quiescent = atomic_load(&released);
    printf("command=%d join_refusals=%d worker_cleanup_observed=%d\n", rc, attempted, quiescent);
    return !(rc == 1 && attempted && quiescent);
}
