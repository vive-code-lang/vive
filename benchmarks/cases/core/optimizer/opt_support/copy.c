/* Same private-owner allocation, full copy and result publication for both controls. */
#include "runtime.h"
extern bool opt_apply(uint64_t *, size_t, uint64_t *);
bool opt_private_copy(const uint64_t *src, size_t n, uint64_t *out) {
    if (!out || (n && !src)) return false;
    struct vive_row row;
    vive_init(&row, 1);
    if (!vive_allocate(&row, n)) return false;
    if (n) memcpy(row.v.owner.cells, src, n * sizeof(*src));
    uint64_t result;
    bool ok = opt_apply(row.v.owner.cells, n, &result);
    vive_release(&row);
    vive_dispose(&row, 1);
    if (ok) *out = result;
    return ok;
}
