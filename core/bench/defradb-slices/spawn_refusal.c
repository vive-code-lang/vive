#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>

static unsigned budget;
static atomic_uint attempted, started;

void permit_workers(unsigned n) { budget = n; }
unsigned attempts(void) { return atomic_load(&attempted); }
unsigned successes(void) { return atomic_load(&started); }

int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);

int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                          void *(*start)(void *), void *arg) {
    if (atomic_fetch_add(&attempted, 1) >= budget) return EAGAIN;
    int status = __real_pthread_create(thread, attr, start, arg);
    if (!status) atomic_fetch_add(&started, 1);
    return status;
}
