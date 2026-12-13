#include "runtime.h"

extern bool matched_map(size_t, void *, uint64_t *);

uint64_t *matched_acquire(struct vive_row *rows, size_t words) {
    return vv_rt_allocate(&rows[0], words) ? rows[0].v.owner.cells : NULL;
}

void matched_release(struct vive_row *rows) {
    vv_rt_release(&rows[0]);
}

bool collection(size_t n, uint64_t *digest) {
    struct vive_row row;
    vv_rt_init(&row, 1);
    vv_rt_branch = n == 32;
    bool ok = matched_map(vv_rt_branch ? 32 : 65536, &row, digest);
    vv_rt_dispose(&row, 1);
    return ok;
}
