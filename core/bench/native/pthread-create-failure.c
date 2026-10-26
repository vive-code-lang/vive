#include <errno.h>
#include <pthread.h>
#include <stdio.h>

int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                          void *(*start)(void *), void *arg) {
    fputs("pthread_create: EAGAIN\n", stderr);
    return EAGAIN;
}
