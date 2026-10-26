#include "runtime.h"

extern bool matched_map(size_t, void *, uint64_t *);

uint64_t *matched_acquire(struct vive_row *rows, size_t words) {
    return vive_allocate(&rows[0], words) ? rows[0].v.owner.cells : NULL;
}

void matched_release(struct vive_row *rows) {
    vive_release(&rows[0]);
}

bool collection(size_t n, uint64_t *digest) {
    struct vive_row rows[SLOTS];
    vive_init(rows, SLOTS);
    vive_branch = n == 32;
    bool ok = matched_map(vive_branch ? 32 : 65536, rows, digest);
    vive_dispose(rows, SLOTS);
    return ok;
}
