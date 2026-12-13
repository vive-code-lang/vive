#include "calls.h"
#include <stdio.h>

// Compile the probes separately so their calls reach the real allocator and runtime.
void *probe_malloc(size_t n) {
    fputs("malloc\n", stderr);
    return malloc(n);
}
void *probe_calloc(size_t n, size_t size) {
    fputs("calloc\n", stderr);
    return calloc(n, size);
}
void probe_free(void *p) {
    if (p) fputs("free\n", stderr);
    free(p);
}
bool probe_vv_rt_restore(struct vive_row *r, uint64_t *v) {
    fprintf(stderr, "restore %llu\n", (unsigned long long)r->bank);
    return vv_rt_restore(r, v);
}
void probe_vv_rt_forget_saved(struct vive_row *r) {
    fprintf(stderr, "forget %llu\n", (unsigned long long)r->bank);
    vv_rt_forget_saved(r);
}
void probe_vv_rt_dispose(struct vive_row *rows, size_t n) {
    fputs("dispose\n", stderr);
    for (size_t i = 0; i < n; i++)
        fprintf(stderr, "dispose %llu\n", (unsigned long long)rows[i].bank);
    vv_rt_dispose(rows, n);
}
