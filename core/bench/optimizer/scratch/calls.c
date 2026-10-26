#include "runtime.h"
#include <stdio.h>

// Observe actual calls from generated code. Counting frees also catches a
// lost saved word at exit, where the production ABI has no state report.
void *__real_malloc(size_t);
void *__real_calloc(size_t, size_t);
void __real_free(void *);
bool __real_vive_restore(struct vive_row *, uint64_t *);
void __real_vive_forget_saved(struct vive_row *);
void __real_vive_dispose(struct vive_row *, size_t);

void *__wrap_malloc(size_t n) {
    fputs("malloc\n", stderr);
    return __real_malloc(n);
}
void *__wrap_calloc(size_t n, size_t size) {
    fputs("calloc\n", stderr);
    return __real_calloc(n, size);
}
void __wrap_free(void *p) {
    if (p) fputs("free\n", stderr);
    __real_free(p);
}
bool __wrap_vive_restore(struct vive_row *r, uint64_t *v) {
    fprintf(stderr, "restore %llu\n", (unsigned long long)r->bank);
    return __real_vive_restore(r, v);
}
void __wrap_vive_forget_saved(struct vive_row *r) {
    fprintf(stderr, "forget %llu\n", (unsigned long long)r->bank);
    __real_vive_forget_saved(r);
}
void __wrap_vive_dispose(struct vive_row *rows, size_t n) {
    fputs("dispose\n", stderr);
    for (size_t i = 0; i < n; i++)
        fprintf(stderr, "dispose %llu\n", (unsigned long long)rows[i].bank);
    __real_vive_dispose(rows, n);
}
