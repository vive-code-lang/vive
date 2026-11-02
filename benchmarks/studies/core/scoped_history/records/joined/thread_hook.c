// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>

static _Atomic unsigned attempts;
static _Atomic int fail_next;

// Only the checked and hand workers redirect pthread_create to this symbol.
// The actual launch, cancellation behavior and join use the host's pthreads.
int record_pthread_create(pthread_t *thread, const pthread_attr_t *attrs,
                          void *(*worker)(void *), void *context) {
    atomic_fetch_add(&attempts, 1);
    if (atomic_exchange(&fail_next, 0)) return EAGAIN;
    return pthread_create(thread, attrs, worker, context);
}
void inject_failure(int fail) { atomic_store(&fail_next, fail); }
unsigned creation_count(void) { return atomic_load(&attempts); }
