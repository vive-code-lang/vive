/* Use the original glibc allocation interposer. Keep it out of elapsed products. */
#define OWNED_AUDIT_HEAP
#include "alloc_audit.c"
#include <malloc.h>
#include <sys/resource.h>
#include <unistd.h>

struct observed {
    int64_t acquisitions, releases, resizes, requested, live, arena, used, top, brk, minor;
};

struct observed observed_state(void) {
    struct allocation_heap h = allocation_audit_heap();
    struct mallinfo2 m = mallinfo2();
    struct rusage u;
    getrusage(RUSAGE_THREAD, &u);
    return (struct observed) {
        by_malloc + by_calloc + by_realloc_null, releases, resizes, h.total_requested_bytes,
        h.live_requested_bytes, m.arena, m.uordblks, m.keepcost, (intptr_t)sbrk(0), u.ru_minflt
    };
}
