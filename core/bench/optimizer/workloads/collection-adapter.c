#include "runtime.h"

#ifdef VIVE_COLLECTION
#define main collection_cli
#include "collection.c"
#undef main

bool collection(size_t n, uint64_t *digest) {
    struct vive_row rows[SLOTS];
    uint64_t words[SLOTS];
    vive_init(rows, SLOTS);
    vive_branch = n == 32;
    bool ok = ENTRY(rows, words);
    if (ok) *digest = words[DIGEST];
    vive_dispose(rows, SLOTS);
    return ok;
}
#else
extern uint64_t REF(size_t);
bool collection(size_t n, uint64_t *digest) {
    *digest = REF(n);
    return true;
}
#endif
