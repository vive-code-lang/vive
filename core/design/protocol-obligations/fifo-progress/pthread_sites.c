/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include <pthread.h>
#include <stdio.h>
#include <unistd.h>

int __real_pthread_join(pthread_t thread, void **result);
int __real_pthread_cond_wait(pthread_cond_t *condition, pthread_mutex_t *mutex);

int __wrap_pthread_join(pthread_t thread, void **result) {
    dprintf(STDERR_FILENO, "join %ld\n", (long)gettid());
    return __real_pthread_join(thread, result);
}

int __wrap_pthread_cond_wait(pthread_cond_t *condition, pthread_mutex_t *mutex) {
    dprintf(STDERR_FILENO, "condition %ld\n", (long)gettid());
    return __real_pthread_cond_wait(condition, mutex);
}

