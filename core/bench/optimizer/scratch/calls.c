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
bool probe_vive_restore(struct vive_row *r, uint64_t *v) {
    fprintf(stderr, "restore %llu\n", (unsigned long long)r->bank);
    return vive_restore(r, v);
}
void probe_vive_forget_saved(struct vive_row *r) {
    fprintf(stderr, "forget %llu\n", (unsigned long long)r->bank);
    vive_forget_saved(r);
}
void probe_vive_dispose(struct vive_row *rows, size_t n) {
    fputs("dispose\n", stderr);
    for (size_t i = 0; i < n; i++)
        fprintf(stderr, "dispose %llu\n", (unsigned long long)rows[i].bank);
    vive_dispose(rows, n);
}
