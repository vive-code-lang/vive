#include "runtime.h"

#ifdef VIVE_COLLECTION
#define main collection_cli
#include "collection.c"
#undef main

bool collection(size_t n, uint64_t *digest) {
    struct vive_row rows[BENCH_SLOTS];
    uint64_t words[BENCH_SLOTS];
    vv_rt_init(rows, BENCH_SLOTS);
    vv_rt_branch = n == 32;
    bool ok = bench_frame(rows, words);
    if (ok) *digest = words[bench_outputs[0]];
    vv_rt_dispose(rows, BENCH_SLOTS);
    return ok;
}
#else
extern uint64_t REF(size_t);
bool collection(size_t n, uint64_t *digest) {
    *digest = REF(n);
    return true;
}
#endif
