#include "runtime.h"
#include <assert.h>

#ifdef FORCE_FALLBACK
#include <errno.h>
#include <pthread.h>
static unsigned attempts;
int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*fn)(void *), void *arg) {
    (void)thread; (void)attr; (void)fn; (void)arg;
    ++attempts;
    return EAGAIN;
}
#endif

extern bool vive_checked_join(struct vive_row *, uint64_t *);

int main(void) {
    for (unsigned l = 0; l < 2; ++l) for (unsigned r = 0; r < 2; ++r) {
        struct vive_row rows[4];
        uint64_t words[] = {0, l, 0, r};
        vv_rt_init(rows, 4);
        assert(vv_rt_allocate(&rows[0], 1) && vv_rt_allocate(&rows[2], 1));
        vv_rt_save(&rows[3], 83);
        bool result = vive_checked_join(rows, words);
        unsigned held = (LEFT_CAN_RETAIN * l << 1) + RIGHT_CAN_RETAIN * r;
        assert(result == (STATUS_ONLY ? l && r : held == 3));
        assert(rows[0].v.owner.cells == NULL && rows[2].v.owner.cells == NULL);
        assert(rows[0].next == 1 && rows[2].next == 1);
        vv_rt_report(result, rows, 4, (const unsigned char[]){0, 0, 0, 0});
    }
#ifdef FORCE_FALLBACK
    assert(attempts == 4);
#endif
}
