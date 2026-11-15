/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include "linux_launch_actor.h"
#include "linux_thread_refusal.h"
#include <dlfcn.h>
#include <pthread.h>
#include <stdatomic.h>

/* One public call per process. Interpose on the packaged ELF as well as the
 * pointer root, and call the real functions even on a refusal request. */
static atomic_uint attempts, starts, enters, returns, joins;
static atomic_int create_status;
struct start {
    void *(*worker)(void *);
    void *argument;
};

static void *observe_child(void *argument) {
    struct start task = *(struct start *)argument;
    free(argument);
    ++enters;
    void *result = task.worker(task.argument);
    ++returns;
    return result;
}

int pthread_create(pthread_t *id, const pthread_attr_t *attr, void *(*worker)(void *), void *arg) {
    typedef int (*create_fn)(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
    create_fn create = (create_fn)dlsym(RTLD_NEXT, "pthread_create");
    struct start *task = malloc(sizeof *task);
    if (!create || !task) abort();
    *task = (struct start){worker, arg};
    ++attempts;
    int status = create(id, attr, observe_child, task);
    create_status = status;
    if (status == 0) ++starts;
    else free(task);
    return status;
}

int pthread_join(pthread_t id, void **result) {
    typedef int (*join_fn)(pthread_t, void **);
    join_fn join = (join_fn)dlsym(RTLD_NEXT, "pthread_join");
    if (!join) abort();
    int status = join(id, result);
    if (status == 0) ++joins;
    return status;
}

void launch_actor_begin(bool kernel_refusal) {
    if (kernel_refusal) refuse_new_linux_threads();
}

struct launch_observation launch_actor_read(void) {
    return (struct launch_observation){attempts, starts, enters, returns, joins, create_status};
}
