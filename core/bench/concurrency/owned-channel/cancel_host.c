/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <semaphore.h>
#include <stdbool.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool vive_cancelled(uint64_t, uint64_t *);
int __real_pthread_join(pthread_t, void **);
static sem_t parked, joining, release_worker;
static pthread_t child_id;
static atomic_uint made, freed, joined;
static uintptr_t backing;
static uint64_t result = 93;
static bool previously_disabled;

static void wait_for(sem_t *s) {
    int status;
    do status = sem_wait(s); while (status && errno == EINTR);
    assert(!status);
}

void *audit_realloc(void *old, size_t n) {
    assert(!old && n == sizeof(uint64_t));
    void *p = realloc(old, n);
    assert(p); backing = (uintptr_t)p; ++made;
    return p;
}

void audit_free(void *p) {
    if (!p) return;
    assert((uintptr_t)p == backing && *(uint64_t *)p == 713);
    free(p); ++freed;
}

bool channel_test_pause(uint64_t value) {
    assert(value == 713);
    child_id = pthread_self();
    assert(!sem_post(&parked));
    wait_for(&release_worker);
    return true;
}

int __wrap_pthread_join(pthread_t id, void **out) {
    assert(!sem_post(&joining));
    int status = __real_pthread_join(id, out);
    if (!status) ++joined;
    return status;
}

static void *caller(void *arg) {
    (void)arg;
    if (previously_disabled) assert(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL));
    assert(vive_cancelled(713, &result));
    if (previously_disabled) {
        int prior;
        assert(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &prior));
        assert(prior == PTHREAD_CANCEL_DISABLE);
    }
    pthread_testcancel();
    return NULL;
}

int main(int argc, char **argv) {
    assert(argc == 3);
    bool unmasked = !strcmp(argv[1], "unmasked");
    bool parent_cancel = !strcmp(argv[2], "parent");
    bool child_cancel = !strcmp(argv[2], "child");
    previously_disabled = !strcmp(argv[2], "disabled");
    assert(parent_cancel || child_cancel || previously_disabled);
    assert(!sem_init(&parked, 0, 0) && !sem_init(&joining, 0, 0) && !sem_init(&release_worker, 0, 0));
    pthread_t host;
    assert(!pthread_create(&host, NULL, caller, NULL));
    wait_for(&parked);
    wait_for(&joining);
    if (parent_cancel) assert(!pthread_cancel(host));
    if (child_cancel) assert(!pthread_cancel(child_id));
    if (!unmasked || previously_disabled) assert(!sem_post(&release_worker));
    void *status;
    assert(!__real_pthread_join(host, &status));
    assert((status == PTHREAD_CANCELED) == parent_cancel);
    assert(made == 1);
    if (unmasked && !previously_disabled) {
        assert(!freed && joined == (unsigned)child_cancel);
        assert(result == (parent_cancel ? 93u : 713u));
        printf("unmasked %s cancelled, backing still live, child joins %u, output %" PRIu64 "\n", argv[2], (unsigned)joined, result);
        fflush(stdout);
        /* The abandoned child stays parked. It never dereferences its expired caller frame. */
        _Exit(0);
    }
    assert(freed == 1 && joined == 1 && result == 713);
    assert(!sem_destroy(&parked) && !sem_destroy(&joining) && !sem_destroy(&release_worker));
    printf("%s: original backing released once, child joined, output 713\n", argv[2]);
}
