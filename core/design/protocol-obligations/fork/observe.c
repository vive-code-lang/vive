#include "runtime.h"
#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <stdio.h>

extern uint8_t fork_status(vv_rt_procedure, vv_rt_procedure, struct vive_row *, uint64_t *, size_t);
static pthread_t caller;
static bool on_caller[2];

#ifdef FORCE_FALLBACK
static unsigned attempts;
int __wrap_pthread_create(pthread_t *t, const pthread_attr_t *attr, void *(*fn)(void *), void *arg) {
    (void)t; (void)attr; (void)fn; (void)arg;
    ++attempts;
    return EAGAIN;
}
#endif

static bool action(struct vive_row *row, uint64_t *word) {
    on_caller[row->bank] = pthread_equal(pthread_self(), caller);
    if (!*word) vv_rt_release(row);
    return *word != 0;
}

static void observe(unsigned l, unsigned r, bool paired) {
    struct vive_row rows[2];
    uint64_t words[] = {l, r};
    vv_rt_init(rows, 2);
    assert(vv_rt_allocate(&rows[0], 1) && vv_rt_allocate(&rows[1], 1));
    unsigned status = paired ? fork_status(action, action, rows, words, 1)
                             : vv_rt_fork(action, action, rows, words, 1);
    bool first = rows[0].v.owner.cells != NULL;
    bool second = rows[1].v.owner.cells != NULL;
    assert(first == l && second == r);
#ifdef FORCE_FALLBACK
    assert(on_caller[0] && on_caller[1]);
#else
    assert(on_caller[0] && !on_caller[1]);
#endif
    if (paired) {
        assert(status == 2 * l + r);
        if (status & 2) vv_rt_release(&rows[0]);
        if (status & 1) vv_rt_release(&rows[1]);
    } else {
        assert(status == (l && r));
        if (first) vv_rt_release(&rows[0]);
        if (second) vv_rt_release(&rows[1]);
    }
    printf("%s %u %u => %u, held %u %u\n", paired ? "pair" : "and", l, r, status, first, second);
    vv_rt_dispose(rows, 2);
}

int main(void) {
    caller = pthread_self();
    for (unsigned l = 0; l < 2; ++l) for (unsigned r = 0; r < 2; ++r) {
        observe(l, r, false);
        observe(l, r, true);
    }
#ifdef FORCE_FALLBACK
    assert(attempts == 8);
#endif
}
